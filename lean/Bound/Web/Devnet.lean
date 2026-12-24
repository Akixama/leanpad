import Bound.Web.Perps

/-!
# BoundPerp on devnet

BoundPerp runs on Solana devnet with one SOL market (`onchain/devnet.json`). Lean reads the program,
the market, every position and the Pyth price from devnet, decodes the bytes itself and checks them
against `Bound.Perp`: the rules are `Valid`, the live state meets `Inv`, and each deposit, open,
close or withdrawal passes `step` before a transaction is built. Lean compiles that transaction byte
by byte; the wallet signs exactly it, and the server refuses any other bytes.
-/

namespace Bound.Web
open Lean Bound.Html Bound.Perp

def devnetRpc : IO String := return (← IO.getEnv "BOUND_DEVNET_RPC").getD "https://api.devnet.solana.com"

def drpc (method : String) (params : Json) (ttl : Nat := 0) : IO Json := do
  rpcAt (← devnetRpc) method params ttl

def explorerLink (kind key : String) (text : String := shortKey key) (mainnet : Bool := false) : String :=
  s!"<a class='text-link mono' href='https://explorer.solana.com/{kind}/{key}{if mainnet then "" else "?cluster=devnet"}' target='_blank' rel='noopener'>{esc text}</a>"

/-- One RPC call: method, params and how long its answer may be reused. -/
abbrev Rpc := String → Json → Nat → IO Json

def devnetCall : Rpc := fun method params ttl => drpc method params ttl

def upgradeableLoader : String := "BPFLoaderUpgradeab1e11111111111111111111111"

/-! ## The deployment -/

structure Deployment where
  program : String
  programData : String
  market : String
  pda : String
  vault : String
  mint : String
  pyth : String
  soSha256 : String
  soBytes : Nat

/-- `onchain/devnet.json`, written by the deployer. -/
def readDeployment : IO (Option Deployment) := do
  let path : System.FilePath := "onchain/devnet.json"
  unless ← path.pathExists do return none
  let some j := (Json.parse (← IO.FS.readFile path)).toOption | return none
  let d : Deployment :=
    { program := str j "programId", programData := str j "programData", market := str j "market"
      pda := str j "marketPda", vault := str j "vault", mint := str j "mint", pyth := str j "pyth"
      soSha256 := str j "soSha256", soBytes := (natOf (j.getObjValD "soBytes")).getD 0 }
  return some d

/-! ## Reading the accounts -/

def u64At (d : Array UInt8) (o : Nat) : Nat := readLE d o 8
def keyAt (d : Array UInt8) (o : Nat) : String := base58Encode (d.extract o (o + 32))

/-- A market account: 280 bytes, laid out as `onchain/BoundPerp.lean` states. -/
structure ChainMarket where
  rules : Market
  vault : Nat
  pool : Nat
  shares : Nat
  fees : Nat
  collateral : Nat
  reserved : Nat
  openCount : Nat
  mint : String
  vaultKey : String
  feed : String
  pda : String

def decodeMarket (d : Array UInt8) : Option ChainMarket :=
  if d.size != 280 || byteAt d 0 != 1 then none else
  some { rules := { maxLeverage := u64At d 168, maintenanceBps := u64At d 176, feeBps := u64At d 184,
                    maxProfit := u64At d 192, maxConfBps := u64At d 200, maxAgeSec := u64At d 208, borrowBps := u64At d 272 },
         vault := u64At d 216, pool := u64At d 224, shares := u64At d 232, fees := u64At d 240,
         collateral := u64At d 248, reserved := u64At d 256, openCount := u64At d 264,
         mint := keyAt d 40, vaultKey := keyAt d 72, feed := toHex (d.extract 104 136), pda := keyAt d 136 }

/-- A position account: 112 bytes. -/
structure ChainPosition where
  key : String
  market : String
  owner : String
  q : Position

def decodePosition (key : String) (d : Array UInt8) : Option ChainPosition :=
  if d.size != 112 || byteAt d 0 != 1 then none else
  some { key, market := keyAt d 8, owner := keyAt d 40,
         q := { long := byteAt d 1 == 1, size := u64At d 72, entry := u64At d 80, collateral := u64At d 88,
                reserve := u64At d 96, openedAt := u64At d 104 } }

/-- An SPL token account's balance, at byte 64. -/
def tokenBalance (d : Array UInt8) : Option Nat := if d.size < 72 then none else some (u64At d 64)

def accountsOf (r : Json) : List (String × Array UInt8) :=
  (arr r).toList.filterMap fun e => do
    let a ← accountOf (e.getObjValD "account")
    pure (str e "pubkey", a.data)

/-! ## The live market, checked -/

structure Live where
  dep : Deployment
  slot : Nat
  /-- The program account points at its ProgramData, and the upgradeable loader owns both. -/
  programOk : Bool
  /-- sha256 of the program's bytes on devnet, worked out in Lean. -/
  chainHash : String
  /-- sha256 of `onchain/build/bound_perp.so` here, if it was built. -/
  localHash : Option String
  market : ChainMarket
  positions : List ChainPosition
  vaultBalance : Nat
  pyth : Except String PythPrice
  oracle : Oracle

def Live.state (l : Live) : State :=
  { vault := l.market.vault, pool := l.market.pool, shares := l.market.shares, fees := l.market.fees,
    positions := l.positions.map (·.q) }

/-- What Lean checks of the live market, each with its reason. -/
def Live.checks (l : Live) : List (String × String × Bool) :=
  let s := l.state
  let m := l.market.rules
  [("The program is this repository's build", "sha256 on devnet = " ++ (if l.localHash.isSome then "build/bound_perp.so" else "devnet.json"),
      l.programOk && l.chainHash == l.localHash.getD l.dep.soSha256),
   ("The market's rules are valid", "m.Valid", (validChecks m).all id),
   ("The vault adds up", "vault = pool + fees + collateral", decide (s.vault = s.pool + s.fees + collateralOf s.positions)),
   ("The pool covers every win", "reserved ≤ pool", decide (reservedOf s.positions ≤ s.pool)),
   ("Every position is within its rules", "notional ≤ lev × col ∧ reserve = cap × col",
      s.positions.all fun q => decide (notional q.size q.entry ≤ m.maxLeverage * q.collateral) && decide (q.reserve = m.maxProfit * q.collateral)),
   ("Lean's sums match the market's own", s!"{l.positions.length} positions read",
      l.positions.length == l.market.openCount && reservedOf s.positions == l.market.reserved && collateralOf s.positions == l.market.collateral),
   ("The vault holds what the market records", "token balance ≥ vault", decide (l.vaultBalance ≥ s.vault))]

def checkPyth (a : Option Account) (feed : String) (now : Int) : Except String PythPrice × Oracle :=
  let r : Except String PythPrice := match a with
    | none => .error "Price account not found"
    | some a => if a.owner != pythReceiver then .error "Not owned by Pyth's receiver program" else
      match decodePyth a.data with
      | none => .error "Price account could not be decoded"
      | some p => if p.feedId != feed then .error "The account holds another feed" else .ok p
  (r, match r with | .ok p => p.oracle now | .error _ => ⟨0, 0, 0, now.toNat⟩)

/-- Several accounts in one request, in the order asked, with the slot they were read at. -/
def devnetAccounts (keys : Array String) (ttl : Nat := 0) (call : Rpc := devnetCall) : IO (Nat × Array (Option Account)) := do
  let r ← call "getMultipleAccounts" (Json.arr #[Json.arr (keys.map Json.str), Json.mkObj [("encoding", "base64"), ("commitment", "confirmed")]]) ttl
  let slot := ((r.getObjValD "context").getObjValAs? Nat "slot").toOption.getD 0
  let values := arr (r.getObjValD "value")
  return (slot, keys.mapIdx fun i _ => values[i]? >>= accountOf)

/-- The program's hashes, worked out once and kept for ten minutes. -/
initialize programCheckRef : IO.Ref (Option (Nat × Bool × String × Option String)) ← IO.mkRef none

def checkProgram (dep : Deployment) : IO (Bool × String × Option String) := do
  let now ← IO.monoMsNow
  if let some (at_, v) ← programCheckRef.get then
    if now - at_ < 600000 then return v
  let (_, accs) ← devnetAccounts #[dep.program, dep.programData]
  let programOk := match accs[0]?.join, accs[1]?.join with
    | some p, some d => p.owner == upgradeableLoader && d.owner == upgradeableLoader && keyAt p.data 4 == dep.programData
    | _, _ => false
  let chainHash := match accs[1]?.join with
    | some d => toHex (sha256 (d.data.extract 45 (45 + dep.soBytes)))
    | none => ""
  let soPath : System.FilePath := "onchain/build/bound_perp.so"
  let localHash ← if ← soPath.pathExists then pure (some (toHex (sha256 (← IO.FS.readBinFile soPath).data))) else pure none
  programCheckRef.set (some (now, programOk, chainHash, localHash))
  return (programOk, chainHash, localHash)

def readLive : IO Live := do
  let some dep ← readDeployment | throw <| IO.userError "BoundPerp has no devnet deployment here (onchain/devnet.json)"
  let positionsTask ← IO.asTask (drpc "getProgramAccounts" (Json.arr #[dep.program, Json.mkObj [("encoding", "base64"), ("commitment", "confirmed"),
    ("filters", Json.arr #[Json.mkObj [("dataSize", (112 : Nat))], Json.mkObj [("memcmp", Json.mkObj [("offset", (8 : Nat)), ("bytes", dep.market)])]])]]))
  let programTask ← IO.asTask (checkProgram dep)
  let (slot, accs) ← devnetAccounts #[dep.market, dep.vault, dep.pyth]
  let some ma := accs[0]?.join | throw <| IO.userError "The devnet market account was not found"
  if ma.owner != dep.program then throw <| IO.userError "The devnet market is not owned by BoundPerp"
  let some market := decodeMarket ma.data | throw <| IO.userError "The devnet market could not be decoded"
  let now : Int := ((← wallMs) / 1000 : Nat)
  let (pyth, oracle) := checkPyth accs[2]?.join market.feed now
  let positions := (accountsOf (← IO.ofExcept positionsTask.get)).filterMap fun (k, d) => decodePosition k d
  let (programOk, chainHash, localHash) ← IO.ofExcept programTask.get
  return { dep, slot, programOk, chainHash, localHash, market, positions,
           vaultBalance := (accs[1]?.join.bind (tokenBalance ·.data)).getD 0, pyth, oracle }

/-! ## A wallet's view -/

/-- `createWithSeed`: the address a base key and a seed give an account owned by `owner`. -/
def withSeed (base : Pubkey) (seed : String) (owner : Pubkey) : Pubkey :=
  sha256 (base ++ seed.toUTF8.data ++ owner)

def lpSeed : String := "bound-lp"

structure WalletView where
  wallet : String
  sol : Nat
  ata : String
  usdc : Option Nat
  lp : String
  shares : Nat
  mine : List ChainPosition

def keyOf (s : String) : IO Pubkey := do
  let some k := base58Decode32 s | throw <| IO.userError "Connect a valid Solana wallet"
  return k

def associated (wallet mint : Pubkey) : IO Pubkey := do
  let some (a, _) := findProgramAddress [wallet, ← keyOf tokenProgram, mint] (← keyOf ataProgram)
    | throw <| IO.userError "Lean could not derive the token account"
  return a

def readWallet (l : Live) (wallet : String) : IO WalletView := do
  let w ← keyOf wallet
  let ata ← associated w (← keyOf l.dep.mint)
  let lp := withSeed w lpSeed (← keyOf l.dep.program)
  let r ← drpc "getMultipleAccounts" (Json.arr #[Json.arr #[wallet, base58Encode ata, base58Encode lp],
    Json.mkObj [("encoding", "base64"), ("commitment", "confirmed")]])
  let values := arr (r.getObjValD "value")
  let sol := ((values[0]?.getD Json.null).getObjValAs? Nat "lamports").toOption.getD 0
  let usdc := (values[1]? >>= accountOf) >>= (tokenBalance ·.data)
  let shares := match values[2]? >>= accountOf with
    | some a => if a.owner == l.dep.program && a.data.size == 80 && keyAt a.data 40 == wallet then u64At a.data 72 else 0
    | none => 0
  return { wallet, sol, ata := base58Encode ata, usdc, lp := base58Encode lp, shares,
           mine := l.positions.filter (·.owner == wallet) }

/-! ## Transactions, compiled in Lean -/

structure Meta where
  key : Pubkey
  signer : Bool
  writable : Bool

structure Ix where
  program : Pubkey
  accounts : List Meta
  data : Array UInt8

def compactU16 (n : Nat) : Array UInt8 :=
  if n < 0x80 then #[n.toUInt8]
  else if n < 0x4000 then #[(n % 128 + 128).toUInt8, (n / 128).toUInt8]
  else #[(n % 128 + 128).toUInt8, (n / 128 % 128 + 128).toUInt8, (n / 16384).toUInt8]

def leBytes (n width : Nat) : Array UInt8 := (List.range width).toArray.map fun i => (n / 256 ^ i % 256).toUInt8

/-- A legacy message: the payer first, then signers that write, signers that read, accounts that are
    written and accounts that are read, each key once with its flags merged. -/
def compileMessage (payer : Pubkey) (ixs : List Ix) (blockhash : Pubkey) : Array UInt8 := Id.run do
  let add (keys : Array Meta) (a : Meta) : Array Meta :=
    match keys.findIdx? (·.key == a.key) with
    | some i => keys.modify i fun k => { k with signer := k.signer || a.signer, writable := k.writable || a.writable }
    | none => keys.push a
  let mut keys : Array Meta := #[⟨payer, true, true⟩]
  for ix in ixs do
    for a in ix.accounts do keys := add keys a
    keys := add keys ⟨ix.program, false, false⟩
  let group (s w : Bool) := keys.filter fun k => k.signer == s && k.writable == w
  let ordered := group true true ++ group true false ++ group false true ++ group false false
  let idx (k : Pubkey) : UInt8 := ((ordered.findIdx? (·.key == k)).getD 0).toUInt8
  let mut out : Array UInt8 := #[(group true true ++ group true false).size.toUInt8, (group true false).size.toUInt8,
    (group false false).size.toUInt8]
  out := out ++ compactU16 ordered.size
  for k in ordered do out := out ++ k.key
  out := out ++ blockhash ++ compactU16 ixs.length
  for ix in ixs do
    out := out.push (idx ix.program)
    out := out ++ compactU16 ix.accounts.length ++ (ix.accounts.map (idx ·.key)).toArray
    out := out ++ compactU16 ix.data.size ++ ix.data
  return out

/-- The transaction a wallet signs: one empty signature slot per signer, then the message. -/
def unsigned (message : Array UInt8) : Array UInt8 :=
  let n := byteAt message 0
  compactU16 n ++ (Array.replicate (64 * n) 0) ++ message

def metaW (k : Pubkey) : Meta := ⟨k, false, true⟩
def metaR (k : Pubkey) : Meta := ⟨k, false, false⟩
def signerW (k : Pubkey) : Meta := ⟨k, true, true⟩

/-- System `CreateAccountWithSeed`, paid for and based on the wallet, so the wallet is the only signer. -/
def createWithSeedIx (wallet target : Pubkey) (seed : String) (lamports space : Nat) (owner : Pubkey) : IO Ix := do
  return { program := ← keyOf systemProgram, accounts := [signerW wallet, metaW target],
           data := leBytes 3 4 ++ wallet ++ leBytes seed.utf8ByteSize 8 ++ seed.toUTF8.data ++ leBytes lamports 8 ++ leBytes space 8 ++ owner }

structure Keys where
  program : Pubkey
  market : Pubkey
  pda : Pubkey
  vault : Pubkey
  mint : Pubkey
  pyth : Pubkey
  token : Pubkey

def keysOf (d : Deployment) : IO Keys := do
  return { program := ← keyOf d.program, market := ← keyOf d.market, pda := ← keyOf d.pda, vault := ← keyOf d.vault,
           mint := ← keyOf d.mint, pyth := ← keyOf d.pyth, token := ← keyOf tokenProgram }

/-! ## Preparing an action -/

inductive PerpAction where
  | deposit (amount : Nat)
  | withdraw (shares : Nat)
  | openPosition (long : Bool) (collateral leverage : Nat)
  | close (position : String)

structure PerpPrepared where
  approved : Bool
  title : String
  checks : List (String × String × Bool)
  facts : List (String × String)
  transaction : String := ""
  id : String := ""

structure DevnetPrepared where
  message : Array UInt8
  wallet : String
  expires : Nat

initialize devnetPreparedRef : IO.Ref (Std.HashMap String DevnetPrepared) ← IO.mkRef {}

def rentFor (space : Nat) (call : Rpc := devnetCall) : IO Nat := do
  let r ← call "getMinimumBalanceForRentExemption" (Json.arr #[space]) 600000
  return (natOf r).getD ((128 + space) * 6960)

def parseAction (form : List (String × String)) : Except String PerpAction := do
  let get k := (lookup form k).getD ""
  match get "action" with
  | "deposit" => return .deposit (← parseScaled (get "amount") 6)
  | "withdraw" => return .withdraw ((get "shares").toNat?.getD 0)
  | "open" => return .openPosition (get "side" != "short") (← parseScaled (get "collateral") 6) (← parseScaled (get "leverage") 0)
  | "close" => return .close (get "position")
  | _ => throw "Unknown action"

def ataCheck (v : WalletView) : String × String × Bool :=
  ("You have a devnet USDC account", shortKey v.ata, v.usdc.isSome)

def preparePerp (form : List (String × String)) : IO PerpPrepared := do
  let action ← match parseAction form with | .ok a => pure a | .error e => throw <| IO.userError e
  let wallet := (lookup form "wallet").getD ""
  let l ← readLive
  let v ← readWallet l wallet
  let k ← keysOf l.dep
  let wk ← keyOf wallet
  let m := l.market.rules
  let s := l.state
  let o := l.oracle
  let usdc := v.usdc.getD 0
  let (title, checks, facts, ixs) ← match action with
    | .deposit a =>
      let lp ← keyOf v.lp
      let create ← if v.shares == 0 then pure [← createWithSeedIx wk lp lpSeed (← rentFor 80) 80 k.program] else pure []
      pure (s!"Deposit {money a} into the pool",
        [ataCheck v, ("Your wallet holds it", s!"{money usdc} ≥ {money a}", decide (a ≤ usdc)),
         ("step accepts the deposit", "step m s (.deposit a) ≠ none", (step m s (.deposit a)).isSome)],
        [("Shares minted", commas (minted s a)), ("Pool after", money (s.pool + a)), ("LP account", explorerLink "address" v.lp)],
        create ++ [{ program := k.program, accounts := [signerW wk, metaW k.market, metaW lp, metaW (← keyOf v.ata), metaW k.vault, metaR k.mint, metaR k.token],
                     data := #[1] ++ leBytes a 8 }])
    | .withdraw sh =>
      let sh := if sh == 0 then v.shares else sh
      let amount := if s.shares == 0 then 0 else sh * s.pool / s.shares
      pure (s!"Withdraw {money amount} from the pool",
        [ataCheck v, ("The shares are yours", s!"{commas sh} ≤ {commas v.shares}", decide (0 < sh ∧ sh ≤ v.shares)),
         ("step accepts the withdrawal", "reserved + amount ≤ pool", (step m s (.withdraw sh)).isSome)],
        [("Shares burned", commas sh), ("Paid to you", money amount), ("Pool after", money (s.pool - amount))],
        [{ program := k.program, accounts := [signerW wk, metaW k.market, metaW (← keyOf v.lp), metaW (← keyOf v.ata), metaW k.vault, metaR k.pda, metaR k.mint, metaR k.token],
           data := #[2] ++ leBytes sh 8 }])
    | .openPosition long c lev =>
      let size := sizeFor m c lev o.price
      let q := opened m long size c o.price o.now
      let seed := "p" ++ (← randomHex 6)
      let pos := withSeed wk seed k.program
      let labels := ["The Pyth price is good", "The size is not zero", "The collateral covers the fee", "Within the leverage cap", "The pool can pay the largest win"]
      let exprs := ["o.ok m", "0 < notional", "openFee < c", "notional ≤ maxLeverage × col", "reserved + reserve ≤ pool"]
      let opens := openChecks m s long size c o
      pure (s!"Open a {lev}x {if long then "long" else "short"} with {money c}",
        [ataCheck v, ("Your wallet holds the collateral", s!"{money usdc} ≥ {money c}", decide (c ≤ usdc)),
         ("Leverage within the market's", s!"1 ≤ {lev} ≤ {m.maxLeverage}", decide (1 ≤ lev ∧ lev ≤ m.maxLeverage))] ++
          ((labels.zip exprs).zip opens).map (fun ((a, b), ok) => (a, b, ok)),
        [("Size", s!"{decimal size 9 4} SOL"), ("Entry, Pyth on devnet", money o.price), ("Collateral after fee", money q.collateral),
         ("Pool reserves", money q.reserve), ("Liquidation price", money (liquidationPrice m q)), ("Position account", explorerLink "address" (base58Encode pos))],
        [← createWithSeedIx wk pos seed (← rentFor 112) 112 k.program,
         { program := k.program, accounts := [signerW wk, metaW k.market, metaW pos, metaW (← keyOf v.ata), metaW k.vault, metaR k.mint, metaR k.token, metaR k.pyth],
           data := #[3, if long then 1 else 0] ++ leBytes size 8 ++ leBytes c 8 }])
    | .close key =>
      let some p := v.mine.find? (·.key == key) | throw <| IO.userError "That position is not yours or is already closed"
      let q := p.q
      pure (s!"Close your {if q.long then "long" else "short"}",
        [ataCheck v, ("The position is yours", shortKey key, true), ("The Pyth price is good", "o.ok m", o.ok m)],
        [("Price now", money o.price), ("Borrow fee so far", money (q.borrow m o.now) 4), ("A close pays", money (payout m q o.price o.now)),
         ("You put in", money (q.collateral + openFee m q.size q.entry))],
        [{ program := k.program, accounts := [signerW wk, metaW k.market, metaW (← keyOf key), metaW (← keyOf v.ata), metaW k.vault, metaR k.pda, metaR k.mint, metaR k.token, metaR k.pyth],
           data := #[4] }])
  let approved := checks.all (·.2.2)
  if !approved then return { approved, title, checks, facts }
  let bh ← drpc "getLatestBlockhash" (Json.arr #[Json.mkObj [("commitment", "confirmed")]])
  let some blockhash := base58Decode32 (str (bh.getObjValD "value") "blockhash") | throw <| IO.userError "Devnet returned no blockhash"
  let message := compileMessage wk ixs blockhash
  let id ← randomHex 16
  let now ← IO.monoMsNow
  devnetPreparedRef.modify fun t => (t.filter fun _ p => p.expires > now).insert id { message, wallet, expires := now + 60000 }
  return { approved, title, checks, facts, transaction := base64Encode (unsigned message), id }

/-! ## Sending what the wallet signed -/

def programError (msg : String) : String :=
  let names := [("0x1", "the market account is wrong"), ("0x2", "the Pyth price is stale, uncertain or unverified"),
    ("0x3", "the position breaks the market's rules"), ("0x4", "the position is healthy"),
    ("0x5", "the pool has too little liquidity"), ("0x6", "there are no fees to claim")]
  match names.find? fun (c, _) => (msg.splitOn s!"custom program error: {c}").length > 1 with
  | some (_, why) => s!"BoundPerp refused: {why}"
  | none => msg

structure PerpSent where
  signature : String
  status : String

def executePerp (id signedB64 : String) (explain : String → String := programError) (call : Rpc := devnetCall) : IO PerpSent := do
  let some p := (← devnetPreparedRef.get)[id]? | throw <| IO.userError "Prepared transaction expired or was already sent"
  devnetPreparedRef.modify (·.erase id)
  if (← IO.monoMsNow) > p.expires then throw <| IO.userError "Prepared transaction expired; prepare it again"
  let some bytes := base64Decode signedB64 | throw <| IO.userError "The wallet returned an unreadable transaction"
  let some (sigs, message) := splitTransaction bytes | throw <| IO.userError "The wallet returned an unreadable transaction"
  if message != p.message then throw <| IO.userError "Signed transaction differs from the one Lean built"
  if (sigs[0]?.getD #[]).all (· == 0) then throw <| IO.userError "Wallet signature is missing"
  let sent ← try call "sendTransaction" (Json.arr #[signedB64, Json.mkObj [("encoding", "base64"), ("preflightCommitment", "confirmed")]]) 0
    catch e => throw <| IO.userError (explain (toString e))
  let signature := sent.getStr?.toOption.getD ""
  let mut status := "sent"
  for _ in [0:20] do
    IO.sleep 1000
    let st ← call "getSignatureStatuses" (Json.arr #[Json.arr #[signature]]) 0
    let v := (arr (st.getObjValD "value"))[0]?.getD .null
    if v.isNull then continue
    if !(v.getObjValD "err").isNull then status := "failed"; break
    let c := str v "confirmationStatus"
    if c == "confirmed" || c == "finalized" then status := c; break
  return { signature, status }

/-! ## HTML -/

def checkRows (checks : List (String × String × Bool)) : String :=
  String.join (checks.map fun (lbl, expr, ok) => hypRow lbl expr "" ok)

def factList (facts : List (String × String)) : String :=
  "<dl class='metric-grid devnet-facts'>" ++ String.join (facts.map fun (k, v) => s!"<div><dt>{k}</dt><dd>{v}</dd></div>") ++ "</dl>"

def preparedPerpHtml (p : PerpPrepared) : String :=
  s!"<div class='panel goal devnet-goal'><div class='goal-head'><div class='goal-title'><strong>{esc p.title}</strong><span>devnet</span></div><span class='goal-engine'>Lean 4.36.0</span></div><div class='goal-body'>{checkRows p.checks}" ++
  s!"<div class='goal-target {cls p.approved}'><code><span class='turnstile'>⊢</span> step m s a ≠ none</code><strong>{if p.approved then "Approved" else "Refused"}</strong></div></div>" ++
  factList p.facts ++
  (if p.approved then s!"<button class='button-primary wide' type='button' data-perp-sign>Sign on devnet {iArrow}</button><p class='trade-note'>Checked at the price Lean read just now. BoundPerp checks again when the transaction lands, at the price then.</p>" else "") ++ "</div>"

def sentPerpHtml (x : PerpSent) : String :=
  let ok := x.status == "confirmed" || x.status == "finalized"
  s!"<div class='panel devnet-sent {cls ok}'><strong>{if ok then "Confirmed on devnet" else if x.status == "failed" then "Failed on devnet" else "Sent to devnet"}</strong>" ++
  s!"<span>{explorerLink "tx" x.signature (shortKey x.signature)}</span></div>"

def walletHtml (l : Live) (v : WalletView) : String :=
  let m := l.market.rules
  let o := l.oracle
  let field (lbl name value unit : String) :=
    s!"<label>{lbl}<span class='unit-input'><input name='{name}' inputmode='decimal' value='{value}'><span>{unit}</span></span></label>"
  let lpValue := if l.market.shares == 0 then 0 else v.shares * l.market.pool / l.market.shares
  let row (p : ChainPosition) :=
    let q := p.q
    let pay := payout m q o.price o.now
    let pnl : Int := (pay : Int) - (q.collateral + openFee m q.size q.entry)
    s!"<div class='perp-row devnet-pos'><span>{if q.long then "Long" else "Short"} {decimal q.size 9 3}</span><span class='row-num'>{money q.entry}</span><span class='row-num'>{money (liquidationPrice m q o.now)}</span><span class='row-num'>{money pay}</span><span class='row-num {if pnl ≥ 0 then "up" else "down"}'>{if pnl ≥ 0 then "+" else "−"}{money pnl.natAbs}</span>" ++
    s!"<span><button class='button-secondary' type='button' data-perp-action='close' data-position='{p.key}'>Close</button></span></div>"
  s!"<dl class='metric-grid devnet-facts'><div><dt>Wallet</dt><dd>{explorerLink "address" v.wallet}</dd></div><div><dt>Devnet SOL</dt><dd>{decimal v.sol 9 3}</dd></div>" ++
  s!"<div><dt>Devnet USDC</dt><dd>{match v.usdc with | some u => money u | none => "No account"}</dd></div><div><dt>Your pool share</dt><dd>{money lpValue}</dd></div></dl>" ++
  (if v.usdc.getD 0 == 0 then "<p class='trade-note'>Get devnet USDC from Circle's faucet at <a class='text-link' href='https://faucet.circle.com' target='_blank' rel='noopener'>faucet.circle.com</a> (Solana Devnet), and a little devnet SOL for fees. Set your wallet to devnet so it previews the transaction there.</p>" else "") ++
  "<form class='devnet-form' data-perp-form><div class='launch-pair'>" ++ field "Deposit to the pool" "amount" "10" "USDC" ++
  "<label>&nbsp;<button class='button-secondary wide' type='button' data-perp-action='deposit'>Deposit</button></label></div></form>" ++
  "<form class='devnet-form' data-perp-form>" ++ segmented "side" [("long", "Long"), ("short", "Short")] "long" ++
  "<div class='launch-pair'>" ++ field "Collateral" "collateral" "1" "USDC" ++ field "Leverage" "leverage" "5" "x" ++ "</div>" ++
  s!"<button class='button-primary wide' type='button' data-perp-action='open'>Check and open SOL-PERP {iArrow}</button></form>" ++
  (if v.mine.isEmpty then "" else
    "<div class='panel perp-table devnet-table'><div class='perp-row perp-head'><span>Position</span><span>Entry</span><span>Liquidation</span><span>A close pays</span><span>Profit and loss</span><span></span></div>" ++
    String.join (v.mine.map row) ++ "</div>") ++
  (if v.shares == 0 then "" else
    s!"<p class='trade-note'>You hold {commas v.shares} of the pool's {commas l.market.shares} shares. <button class='text-button' type='button' data-perp-action='withdraw' data-shares='{v.shares}'>Withdraw all</button></p>")

def devnetSection (live : Except String Live) : String :=
  "<section class='content-section' id='devnet'>" ++
  sectionHead "Live on devnet" "BoundPerp runs on Solana devnet with one SOL market. Lean reads the program, the market, every position and the Pyth price from devnet, checks them against the model, and builds each transaction your wallet signs" ++
  match live with
  | .error e => s!"<div class='panel'><p class='trade-error'>Devnet could not be read: {esc e}</p></div></section>"
  | .ok l =>
    let mk := l.market
    let o := l.oracle
    let priceText := match l.pyth with
      | .ok _ => s!"{money o.price}, {o.age}s old"
      | .error e => esc e
    let ok := (l.checks.all (·.2.2))
    s!"<div class='devnet-grid'><div class='panel goal devnet-goal'><div class='goal-head'><div class='goal-title'><strong>{if ok then "Checked" else "Not as stated"}</strong><span>slot {commas l.slot}</span></div><span class='goal-engine'>Lean 4.36.0</span></div><div class='goal-body'>{checkRows l.checks}" ++
    s!"<div class='goal-target {cls ok}'><code><span class='turnstile'>⊢</span> Inv m s, live</code><strong>{if ok then "Holds" else "Fails"}</strong></div></div>" ++
    factList [("Program", explorerLink "address" l.dep.program), ("Market", explorerLink "address" l.dep.market),
      ("SOL, Pyth on devnet", priceText), ("LP pool", money mk.pool), ("Open positions", toString l.positions.length),
      ("Collateral held", money mk.collateral), ("Reserved for wins", money mk.reserved), ("Fees", money mk.fees 4),
      ("Max leverage", s!"{mk.rules.maxLeverage}x"), ("Fee, borrow fee", s!"{mk.rules.feeBps} bps, {mk.rules.borrowBps} bps/h")] ++ "</div>" ++
    "<div class='panel devnet-wallet' data-perp><h3>Trade it with your wallet</h3><p class='trade-copy'>Devnet only: the USDC and SOL here have no value. The pool takes the other side of every position, so it needs liquidity first: deposit, then open.</p>" ++
    s!"<button class='button-primary wide' type='button' data-perp-connect>Connect wallet {iArrow}</button>" ++
    "<div data-perp-wallet></div><div data-perp-result></div><p class='trade-error' role='alert' data-perp-error hidden></p></div></div></section>"

end Bound.Web
