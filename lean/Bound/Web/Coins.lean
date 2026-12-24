import Bound.Web.Devnet

/-!
# Coins

BoundLaunch runs on one network at a time: mainnet when `onchain/mainnet-launch.json` is here, devnet
(`onchain/devnet-launch.json`) otherwise. Anyone can launch a coin on it from the launch page, and buy,
sell, claim or migrate it from the coin's page. Lean reads every coin from the chain and decodes the bytes itself, checks each action with `Bound.Launch.step` on the live state,
and compiles the transaction byte by byte. The wallet signs exactly it, and the server refuses any
other bytes.

Every account a launch makes comes from the creator's wallet and a seed, so the wallet is the only
signer. The coin's name and ticker go on chain as a memo in the launch transaction.
-/

namespace Bound.Web
open Lean Bound.Html

def memoProgram : String := "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr"

/-! ## The deployment -/

structure LaunchDeployment where
  program : String
  programData : String
  soSha256 : String
  soBytes : Nat
  /-- Built with `lean-svm build --certify`, and the lean-svm commit. -/
  certified : Bool := false
  leanSvm : String := ""
  frozen : Bool := false
  mainnet : Bool := false
  /-- Someone outside LeanPad has reviewed the program. -/
  reviewed : Bool := false
  /-- The most SOL, in lamports, this site lets one coin hold. 0 is no limit. The program has no such limit. -/
  limit : Nat := 0

/-- Which network the coins are on: its name in a sentence, and what its SOL is called. -/
def LaunchDeployment.net (d : LaunchDeployment) : String := if d.mainnet then "mainnet" else "devnet"
def LaunchDeployment.solName (d : LaunchDeployment) : String := if d.mainnet then "SOL" else "Devnet SOL"
def LaunchDeployment.link (d : LaunchDeployment) (kind key : String) (text : String := shortKey key) : String :=
  explorerLink kind key text d.mainnet

/-- A curve may graduate at half of what a coin may hold, so the pool has room to trade. -/
def LaunchDeployment.maxGraduation (d : LaunchDeployment) : Nat := d.limit / 2

/-- Would the coin still be inside this site's limit with this much SOL in it? -/
def LaunchDeployment.within (d : LaunchDeployment) (realSol : Nat) : Bool := d.limit == 0 || decide (realSol ≤ d.limit)

/-- `onchain/mainnet-launch.json`, or the file `BOUND_MAINNET_RECORD` names. -/
def mainnetRecord : IO System.FilePath := return (← IO.getEnv "BOUND_MAINNET_RECORD").getD "onchain/mainnet-launch.json"

/-- The coins are on mainnet when its record is here, unless `BOUND_LAUNCH_NET=devnet` says otherwise. -/
def onMainnet : IO Bool := do
  if (← IO.getEnv "BOUND_LAUNCH_NET") == some "devnet" then return false
  (← mainnetRecord).pathExists

/-- The RPC node of the network the coins are on. -/
def launchCall : Rpc := fun method params ttl => do
  let url ← if ← onMainnet then (do match ← IO.getEnv "BOUND_LAUNCH_RPC" with | some u => pure u | none => solanaRpc) else devnetRpc
  rpcAt url method params ttl

def lrpc (method : String) (params : Json) (ttl : Nat := 0) : IO Json := launchCall method params ttl

/-- The record of the launch program, written by the deployer. -/
def readLaunchDeployment : IO (Option LaunchDeployment) := do
  let mainnet ← onMainnet
  let path : System.FilePath ← if mainnet then mainnetRecord else pure "onchain/devnet-launch.json"
  unless ← path.pathExists do return none
  let some j := (Json.parse (← IO.FS.readFile path)).toOption | return none
  return some { program := str j "programId", programData := str j "programData", soSha256 := str j "soSha256",
                soBytes := (natOf (j.getObjValD "soBytes")).getD 0,
                certified := j.getObjValD "certified" == Json.bool true, leanSvm := str j "leanSvm", frozen := j.getObjValD "frozen" == Json.bool true,
                mainnet, reviewed := j.getObjValD "reviewed" == Json.bool true, limit := (natOf (j.getObjValD "limitLamports")).getD 0 }

def launchDeployment : IO LaunchDeployment := do
  let some d ← readLaunchDeployment | throw <| IO.userError "LeanPad's launch program is not deployed in this build"
  return d

/-! ## Reading a coin -/

/-- A BoundLaunch curve account, 224 bytes, as `onchain/BoundLaunch.lean` lays it out. -/
structure Coin where
  key : String
  lamports : Nat
  bump : Nat
  decimals : Nat
  complete : Bool
  migrated : Bool
  mint : String
  creator : String
  vSol : Nat
  vTok : Nat
  realSol : Nat
  sold : Nat
  supply : Nat
  feeBps : Nat
  graduationSol : Nat
  fees : Nat
  trades : Nat
  curveAta : String
  pda : String
  poolReserve : Nat
  burned : Nat

def decodeCoin (key : String) (lamports : Nat) (d : Array UInt8) : Option Coin :=
  if d.size != 224 || byteAt d 0 != 1 then none else
  some { key, lamports, bump := byteAt d 1, decimals := byteAt d 2, complete := byteAt d 3 == 1, migrated := byteAt d 4 == 1,
         mint := keyAt d 8, creator := keyAt d 40, vSol := u64At d 72, vTok := u64At d 80, realSol := u64At d 88,
         sold := u64At d 96, supply := u64At d 104, feeBps := u64At d 112, graduationSol := u64At d 120,
         fees := u64At d 128, trades := u64At d 136, curveAta := keyAt d 144, pda := keyAt d 176,
         poolReserve := u64At d 208, burned := u64At d 216 }

/-- The numbers `Bound.Launch.step` reads. The virtual reserves are today's; `step` uses only the
    supply, the fee and the target from here. -/
def Coin.launch (c : Coin) : Launch.Launch :=
  { decimals := c.decimals, virtualSol := c.vSol, virtualTokens := c.vTok, curveSupply := c.supply,
    poolReserve := c.poolReserve, feeBps := c.feeBps, graduationSol := c.graduationSol }

def Coin.held (c : Coin) : Nat := c.supply + c.poolReserve - c.sold - c.burned

def Coin.state (c : Coin) : Launch.State :=
  { vSol := c.vSol, vTok := c.vTok, realSol := c.realSol, sold := c.sold, held := c.held, burned := c.burned,
    fees := c.fees, vault := c.realSol + c.fees, complete := c.complete, migrated := c.migrated }

/-- Tokens that exist: everything minted, less what migration burned. -/
def Coin.totalSupply (c : Coin) : Nat := c.supply + c.poolReserve - c.burned

/-- Market value at the current price, in lamports. -/
def Coin.marketCap (c : Coin) : Nat := if c.vTok == 0 then 0 else c.vSol * c.totalSupply / c.vTok

def Coin.status (c : Coin) : String :=
  if c.migrated then "In the pool" else if c.complete then "Ready to migrate" else "On the curve"

def coinOfJson (key : String) (v : Json) : Option Coin := do
  let a ← accountOf v
  decodeCoin key ((natOf (v.getObjValD "lamports")).getD 0) a.data

/-- One coin, read from the chain now. It must be an account of LeanPad's launch program. -/
def readCoin (dep : LaunchDeployment) (key : String) : IO Coin := do
  let r ← lrpc "getAccountInfo" (Json.arr #[key, Json.mkObj [("encoding", "base64"), ("commitment", "confirmed")]])
  let v := r.getObjValD "value"
  if v.isNull then throw <| IO.userError "No coin at this address"
  unless str v "owner" == dep.program do throw <| IO.userError "This account is not a LeanPad coin"
  let some c := coinOfJson key v | throw <| IO.userError "This account is not a launched LeanPad coin"
  return c

/-- Every coin the program holds, read in one call and kept for ten seconds. -/
def listCoins (dep : LaunchDeployment) : IO (Nat × List Coin) := do
  let r ← lrpc "getProgramAccounts" (Json.arr #[dep.program, Json.mkObj [("encoding", "base64"), ("commitment", "confirmed"),
    ("withContext", true), ("filters", Json.arr #[Json.mkObj [("dataSize", (224 : Nat))]])]]) 10000
  let slot := ((r.getObjValD "context").getObjValAs? Nat "slot").toOption.getD 0
  let coins := (arr (r.getObjValD "value")).toList.filterMap fun it =>
    coinOfJson (str it "pubkey") (it.getObjValD "account")
  return (slot, coins.mergeSort fun a b => decide (a.realSol + a.trades ≥ b.realSol + b.trades))

/-! ## The name, from the launch memo -/

initialize coinNamesRef : IO.Ref (Std.HashMap String (String × String)) ← IO.mkRef {}

/-- `leanpad|TICKER|Name`, as the launch transaction's memo wrote it. -/
def parseMemo (logs : Array Json) : Option (String × String) :=
  logs.toList.findSome? fun l =>
    let s := l.getStr?.toOption.getD ""
    match (s.splitOn "\"leanpad|").drop 1 |>.head? with
    | none => none
    | some rest =>
      match (rest.dropEnd 1).toString.splitOn "|" with
      | ticker :: name :: _ => some ((label name 32), (label ticker 10).toUpper)
      | _ => none

/-- The coin's name and ticker. The first transaction that touched the curve is its launch. -/
def coinName (key : String) : IO (String × String) := do
  if let some n := (← coinNamesRef.get)[key]? then return n
  let sigs := arr (← lrpc "getSignaturesForAddress" (Json.arr #[key, Json.mkObj [("limit", (1000 : Nat)), ("commitment", "confirmed")]]))
  let some first := sigs.back? | return ("Unnamed coin", "COIN")
  let tx ← lrpc "getTransaction" (Json.arr #[str first "signature", Json.mkObj [("encoding", "json"), ("commitment", "confirmed"), ("maxSupportedTransactionVersion", (0 : Nat))]])
  if tx.isNull then return ("Unnamed coin", "COIN")
  let n := (parseMemo (arr ((tx.getObjValD "meta").getObjValD "logMessages"))).getD ("Unnamed coin", "COIN")
  coinNamesRef.modify (·.insert key n)
  return n

def coinNameOr (key : String) : IO (String × String) := do
  try coinName key catch _ => pure ("Unnamed coin", "COIN")

/-! ## Instructions -/

structure CoinKeys where
  program : Pubkey
  curve : Pubkey
  pda : Pubkey
  bump : Nat
  mint : Pubkey
  curveAta : Pubkey

def pdaOf (program curve : Pubkey) : IO (Pubkey × Nat) := do
  let some p := findProgramAddress ["bndl".toUTF8.data, curve] program | throw <| IO.userError "No curve PDA"
  return p

/-- The accounts a new launch makes, all from the creator's wallet and one seed. -/
def newCoinKeys (program wallet : Pubkey) (seed : String) : IO CoinKeys := do
  let token ← keyOf tokenProgram
  let curve := withSeed wallet s!"c{seed}" program
  let (pda, bump) ← pdaOf program curve
  return { program, curve, pda, bump, mint := withSeed wallet s!"m{seed}" token, curveAta := withSeed wallet s!"a{seed}" token }

def coinKeys (program : Pubkey) (c : Coin) : IO CoinKeys := do
  return { program, curve := ← keyOf c.key, pda := ← keyOf c.pda, bump := c.bump, mint := ← keyOf c.mint, curveAta := ← keyOf c.curveAta }

def memoIx (text : String) : IO Ix := do
  return { program := ← keyOf memoProgram, accounts := [], data := text.toUTF8.data }

def createAtaIx (wallet mint : Pubkey) : IO (Pubkey × Ix) := do
  let ata ← associated wallet mint
  return (ata, {
    program := ← keyOf ataProgram, data := #[1],
    accounts := [signerW wallet, metaW ata, metaR wallet, metaR mint, metaR (← keyOf systemProgram), metaR (← keyOf tokenProgram)] })

/-- The launch: three accounts from seeds, a plain SPL mint the PDA controls, the curve's token
    account, BoundLaunch's Launch, and the memo with the name. Rent is (curve, mint, token account). -/
def launchIxs (wallet : Pubkey) (k : CoinKeys) (seed : String) (l : Launch.Launch) (name ticker : String)
    (rent : Nat × Nat × Nat) : IO (List Ix) := do
  let token ← keyOf tokenProgram
  let (rCurve, rMint, rAta) := rent
  let initMint : Ix := { program := token, accounts := [metaW k.mint], data := #[20, l.decimals.toUInt8] ++ k.pda ++ #[0] }
  let initAta : Ix := { program := token, accounts := [metaW k.curveAta, metaR k.mint], data := #[18] ++ k.pda }
  let launch : Ix := {
    program := k.program,
    accounts := [signerW wallet, metaW k.curve, metaR k.pda, metaW k.mint, metaW k.curveAta, metaR token],
    data := #[0, k.bump.toUInt8] ++ leBytes l.virtualSol 8 ++ leBytes l.virtualTokens 8 ++ leBytes l.curveSupply 8 ++
      leBytes l.feeBps 8 ++ leBytes l.graduationSol 8 ++ leBytes l.poolReserve 8 }
  return [← createWithSeedIx wallet k.curve s!"c{seed}" rCurve 224 k.program,
          ← createWithSeedIx wallet k.mint s!"m{seed}" rMint 82 token, initMint,
          ← createWithSeedIx wallet k.curveAta s!"a{seed}" rAta 165 token, initAta,
          launch, ← memoIx s!"leanpad|{ticker}|{name}"]

def buyIxs (wallet : Pubkey) (k : CoinKeys) (createAta : Bool) (lamports minOut : Nat) : IO (List Ix) := do
  let (ata, create) ← createAtaIx wallet k.mint
  let buy : Ix := {
    program := k.program,
    accounts := [signerW wallet, metaW k.curve, metaR k.pda, metaR k.mint, metaW k.curveAta, metaW ata,
                 metaR (← keyOf tokenProgram), metaR (← keyOf systemProgram)],
    data := #[1] ++ leBytes lamports 8 ++ leBytes minOut 8 }
  return (if createAta then [create] else []) ++ [buy]

def sellIx (wallet : Pubkey) (k : CoinKeys) (tokens minOut : Nat) : IO Ix := do
  let ata ← associated wallet k.mint
  return {
    program := k.program,
    accounts := [signerW wallet, metaW k.curve, metaR k.mint, metaW ata, metaW k.curveAta, metaR (← keyOf tokenProgram)],
    data := #[2] ++ leBytes tokens 8 ++ leBytes minOut 8 }

def claimIx (wallet : Pubkey) (k : CoinKeys) : Ix :=
  { program := k.program, accounts := [signerW wallet, metaW k.curve], data := #[3] }

def migrateIx (k : CoinKeys) : IO Ix := do
  return { program := k.program, accounts := [metaW k.curve, metaR k.pda, metaW k.mint, metaW k.curveAta, metaR (← keyOf tokenProgram)],
           data := #[4] }

/-! ## A wallet, for one coin -/

structure CoinWallet where
  wallet : String
  sol : Nat
  ata : String
  tokens : Option Nat

def readCoinWallet (wallet : String) (mint : Option String) : IO CoinWallet := do
  let wk ← keyOf wallet
  let ataKey ← match mint with
    | some m => pure (some (← associated wk (← keyOf m)))
    | none => pure none
  let keys := #[wallet] ++ (ataKey.map (#[base58Encode ·])).getD #[]
  let r ← lrpc "getMultipleAccounts" (Json.arr #[Json.arr (keys.map Json.str), Json.mkObj [("encoding", "base64"), ("commitment", "confirmed")]])
  let values := arr (r.getObjValD "value")
  let sol := (values[0]?.bind fun v => natOf (v.getObjValD "lamports")).getD 0
  let tokens := values[1]? >>= accountOf >>= fun a => tokenBalance a.data
  return { wallet, sol, ata := (ataKey.map base58Encode).getD "", tokens }

/-! ## Preparing what the wallet signs -/

structure CoinPrepared where
  dep : LaunchDeployment
  approved : Bool
  title : String
  checks : List (String × String × Bool)
  facts : List (String × String)
  transaction : String := ""
  id : String := ""

/-- The coin a prepared launch makes, so the page can link to it once it lands. -/
initialize launchedRef : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

def slippageOf (form : List (String × String)) : Nat :=
  min 5000 (((lookup form "slippage").bind String.toNat?).getD 200)

def tokens (raw : Nat) : String := decimal raw 6 2

def launchInputOf (form : List (String × String)) : LaunchInput :=
  let d : LaunchInput := {}
  let get k dflt := (lookup form k).getD dflt
  { name := get "name" d.name, ticker := get "ticker" d.ticker, virtualSol := get "virtualSol" d.virtualSol,
    virtualTokens := get "virtualTokens" d.virtualTokens, curveSupply := get "curveSupply" d.curveSupply,
    poolReserve := get "poolReserve" d.poolReserve, feeBps := get "feeBps" d.feeBps, graduationSol := get "graduationSol" d.graduationSol,
    buySol := get "buySol" d.buySol }

/-- Mainnet blocks are busy, so a transaction there names its compute limit and offers a small priority fee:
    300,000 units at 20,000 micro-lamports, at most 6,000 lamports. -/
def budgetIxs : IO (List Ix) := do
  let p ← keyOf computeBudgetProgram
  return [{ program := p, accounts := [], data := #[2] ++ leBytes 300000 4 }, { program := p, accounts := [], data := #[3] ++ leBytes 20000 8 }]

/-- A network fee with room to spare, in lamports. -/
def feeRoom : Nat := 20000

def prepareCoin (form : List (String × String)) : IO CoinPrepared := do
  let dep ← launchDeployment
  let get k := (lookup form k).getD ""
  let wallet := get "wallet"
  let wk ← keyOf wallet
  let program ← keyOf dep.program
  let slip := slippageOf form
  -- Before an outside review, a launch or a buy on mainnet needs the visitor to say they know the risk,
  -- and this site keeps every coin small. Selling, claiming and migrating are never held back.
  let guarded := dep.mainnet && !dep.reviewed
  let risk : List (String × String × Bool) :=
    if guarded then [("You know the program is not reviewed", "you ticked the box", get "ack" == "1")] else []
  let (title, checks, facts, ixs, launched) ← match get "action" with
    | "launch" =>
      let r ← launchCheck (launchInputOf form)
      let first ← match parseScaled (if (get "firstBuy").isEmpty then "0" else get "firstBuy") 9 with
        | .ok v => pure v | .error e => throw <| IO.userError s!"Buy at launch: {e}"
      let seed ← randomHex 8
      let k ← newCoinKeys program wk seed
      let rent := (← rentFor 224 launchCall, ← rentFor 82 launchCall, ← rentFor 165 launchCall)
      let ataRent := if first > 0 then rent.2.2 else 0
      let cost := rent.1 + rent.2.1 + rent.2.2 + ataRent + first
      let v ← readCoinWallet wallet none
      let s0 := Launch.start r.launch
      let (_, out) := Launch.quoteBuy r.launch s0 first
      let minOut := out * (10000 - slip) / 10000
      let firstOk := first == 0 || (Launch.step r.launch s0 (.buy first minOut)).isSome
      let launchIx ← launchIxs wk k seed r.launch r.input.name r.input.ticker rent
      let buy ← if first > 0 then buyIxs wk k true first minOut else pure []
      pure (s!"Launch {r.input.name} ({r.input.ticker})",
        [("Lean states the launch", "l.Valid", r.valid),
         ("Lean proves every promise for it", "Promises launch", r.certified),
         ("The first buy passes step", "step l (start l) (.buy x min) ≠ none", firstOk)] ++
        (if dep.limit == 0 then [] else
          [("It graduates inside LeanPad's limit", s!"{sol r.launch.graduationSol 2} ≤ {sol dep.maxGraduation 2} SOL", decide (r.launch.graduationSol ≤ dep.maxGraduation)),
           ("The first buy stays inside it", s!"{sol first 2} ≤ {sol dep.limit 2} SOL", dep.within first)]) ++ risk ++
        [
         ("Your wallet pays for it", s!"{sol v.sol 4} ≥ {sol cost 4} SOL", decide (cost + feeRoom ≤ v.sol))],
        [("Coin", s!"{esc r.input.name} · {esc r.input.ticker}"), ("Coin page", s!"<a class='text-link mono' href='/coin/{base58Encode k.curve}'>{shortKey (base58Encode k.curve)}</a>"),
         ("Mint", dep.link "address" (base58Encode k.mint)), ("Minted once", s!"{millions r.launch.totalSupply} M"),
         ("Graduates at", s!"{sol r.launch.graduationSol} SOL"), ("Rent for the accounts", s!"{sol (cost - first) 4} SOL")] ++
        (if first > 0 then [("Your first buy", s!"{sol first 4} SOL for at least {tokens minOut}")] else []),
        launchIx ++ buy, some (base58Encode k.curve))
    | action =>
      let c ← readCoin dep (get "curve")
      let k ← coinKeys program c
      let l := c.launch
      let s := c.state
      let v ← readCoinWallet wallet (some c.mint)
      match action with
      | "buy" =>
        let lamports ← match parseScaled (get "amount") 9 with | .ok v => pure v | .error e => throw <| IO.userError s!"Amount: {e}"
        let (net, out) := Launch.quoteBuy l s lamports
        let minOut := out * (10000 - slip) / 10000
        let next := Launch.step l s (.buy lamports minOut)
        let ataRent ← if v.tokens.isNone then rentFor 165 launchCall else pure 0
        pure (s!"Buy {sol lamports 4} SOL of it",
          [("Trading is open", "¬complete ∨ migrated", decide (!c.complete || c.migrated)),
           ("Your wallet holds it", s!"{sol v.sol 4} ≥ {sol (lamports + ataRent) 4} SOL", decide (lamports + ataRent + feeRoom ≤ v.sol)),
           ("step accepts the buy", "step l s (.buy x min) ≠ none", next.isSome)] ++
           (if dep.limit == 0 then [] else
             [("The coin stays inside LeanPad's limit", s!"{sol (s.realSol + net) 4} ≤ {sol dep.limit 2} SOL", dep.within (s.realSol + net))]) ++ risk,
          [("You get", tokens out), ("At least, after slippage", tokens minOut), ("Fee", s!"{sol (lamports - net) 6} SOL"),
           ("Price after, per million", match next with | some n => s!"{perMillion (Launch.pricePerMillion n)} SOL" | none => "—"),
           ("Progress after", match next with | some n => if c.migrated then "In the pool" else s!"{Launch.progressBps l n / 100}%" | none => "—")],
          ← buyIxs wk k v.tokens.isNone lamports minOut, none)
      | "sell" =>
        let mine := v.tokens.getD 0
        let amount := get "amount"
        let t ← if amount.isEmpty || amount == "all" then pure mine
          else match parseScaled amount 6 with | .ok v => pure v | .error e => throw <| IO.userError s!"Amount: {e}"
        let gross := Launch.sellGross s t
        let net := gross - Launch.feeOf gross l.feeBps
        let minOut := net * (10000 - slip) / 10000
        let next := Launch.step l s (.sell t minOut)
        pure (s!"Sell {tokens t} of it",
          [("Trading is open", "¬complete ∨ migrated", decide (!c.complete || c.migrated)),
           ("The tokens are yours", s!"{tokens t} ≤ {tokens mine}", decide (0 < t ∧ t ≤ mine)),
           ("Your wallet pays the network fee", s!"{sol v.sol 4} SOL", decide (feeRoom ≤ v.sol)),
           ("step accepts the sale", "step l s (.sell t min) ≠ none", next.isSome)],
          [("You get", s!"{sol net 6} SOL"), ("At least, after slippage", s!"{sol minOut 6} SOL"), ("Fee", s!"{sol (gross - net) 6} SOL"),
           ("Price after, per million", match next with | some n => s!"{perMillion (Launch.pricePerMillion n)} SOL" | none => "—")],
          [← sellIx wk k t minOut], none)
      | "claim" =>
        pure ("Claim the coin's fees",
          [("You launched it", shortKey c.creator, decide (c.creator == wallet)), ("There are fees to claim", s!"{sol c.fees 6} SOL", decide (0 < c.fees)),
           ("Your wallet pays the network fee", s!"{sol v.sol 4} SOL", decide (feeRoom ≤ v.sol)),
           ("step takes only the fees", "step l s .claim = some { s with fees := 0 }", (Launch.step l s .claim).isSome)],
          [("Paid to you", s!"{sol c.fees 6} SOL"), ("Reserve, untouched", s!"{sol c.realSol 4} SOL")],
          [claimIx wk k], none)
      | "migrate" =>
        let next := Launch.step l s .migrate
        pure ("Migrate it into the pool",
          [("The curve reached its target", s!"{sol c.realSol 4} ≥ {sol c.graduationSol 4} SOL", c.complete),
           ("Not migrated yet", "¬migrated", !c.migrated),
           ("Your wallet pays the network fee", s!"{sol v.sol 4} SOL", decide (feeRoom ≤ v.sol)),
           ("step accepts the migration", "step l s .migrate ≠ none", next.isSome)],
          (match next with
           | some n => [("Pool opens with", s!"{sol n.vSol 4} SOL"), ("Against", tokens n.vTok), ("Burned", tokens (n.burned - c.burned)),
                        ("Pool price, per million", s!"{perMillion (Launch.pricePerMillion n)} SOL")]
           | none => []),
          [← migrateIx k], none)
      | _ => throw <| IO.userError "Unknown action"
  let approved := checks.all (·.2.2)
  if !approved then return { dep, approved, title, checks, facts }
  let bh ← lrpc "getLatestBlockhash" (Json.arr #[Json.mkObj [("commitment", "confirmed")]])
  let some blockhash := base58Decode32 (str (bh.getObjValD "value") "blockhash") | throw <| IO.userError "Solana returned no blockhash"
  let budget ← if dep.mainnet then budgetIxs else pure []
  let message := compileMessage wk (budget ++ ixs) blockhash
  if (unsigned message).size > 1232 then throw <| IO.userError "The transaction would be too large"
  let id ← randomHex 16
  let now ← IO.monoMsNow
  devnetPreparedRef.modify fun t => (t.filter fun _ p => p.expires > now).insert id { message, wallet, expires := now + 60000 }
  if let some curve := launched then launchedRef.modify (·.insert id curve)
  return { dep, approved, title, checks, facts, transaction := base64Encode (unsigned message), id }

/-- The message names custom error `c` exactly, not one that starts with it. -/
def hasCode (msg c : String) : Bool :=
  ((msg.splitOn s!"custom program error: {c}").drop 1).any fun rest => match rest.toList.head? with
    | some ch => !ch.isAlphanum
    | none => true

def coinError (msg : String) : String :=
  let names := [("0x1", "the curve has graduated and waits for migration"), ("0x2", "the price moved past your slippage"),
    ("0x3", "the curve has sold its supply"), ("0x4", "the mint is not as a launch needs"),
    ("0x5", "the launch numbers are not valid"), ("0x6", "the curve cannot migrate yet")]
  match names.find? fun (c, _) => hasCode msg c with
  | some (_, why) => s!"The launch program refused: {why}"
  | none => msg

structure CoinSent where
  dep : LaunchDeployment
  sent : PerpSent
  coin : Option String

def executeCoin (id signed : String) : IO CoinSent := do
  let coin := (← launchedRef.get)[id]?
  let sent ← executePerp id signed coinError launchCall
  launchedRef.modify (·.erase id)
  return { dep := ← launchDeployment, sent, coin }

/-! ## HTML -/

def preparedCoinHtml (p : CoinPrepared) : String :=
  s!"<div class='panel goal devnet-goal'><div class='goal-head'><div class='goal-title'><strong>{esc p.title}</strong><span>{p.dep.net}</span></div><span class='goal-engine'>Lean 4.36.0</span></div><div class='goal-body'>{checkRows p.checks}" ++
  s!"<div class='goal-target {cls p.approved}'><code><span class='turnstile'>⊢</span> step l s a ≠ none</code><strong>{if p.approved then "Approved" else "Refused"}</strong></div></div>" ++
  factList p.facts ++
  (if p.approved then s!"<button class='button-primary wide' type='button' data-coin-sign>Sign on {p.dep.net} {iArrow}</button><p class='trade-note'>Checked on the state Lean read just now. The program checks the same rules again when the transaction lands.</p>" else "") ++ "</div>"

def sentCoinHtml (x : CoinSent) : String :=
  let ok := x.sent.status == "confirmed" || x.sent.status == "finalized"
  s!"<div class='panel devnet-sent {cls ok}'><strong>{if ok then s!"Confirmed on {x.dep.net}" else if x.sent.status == "failed" then s!"Failed on {x.dep.net}" else s!"Sent to {x.dep.net}"}</strong>" ++
  s!"<span>{x.dep.link "tx" x.sent.signature (shortKey x.sent.signature)}</span></div>" ++
  (match x.coin with
   | some c => if ok then s!"<a class='button-primary wide' href='/coin/{c}'>Open your coin {iArrow}</a>" else ""
   | none => "")

def faucetNote (dep : LaunchDeployment) (sol : Nat) : String :=
  if dep.mainnet || sol ≥ 50000000 then "" else
  "<p class='trade-note'>Get free devnet SOL at <a class='text-link' href='https://faucet.solana.com' target='_blank' rel='noopener'>faucet.solana.com</a>, and set your wallet to devnet so it previews the transaction there.</p>"

def coinWalletHtml (dep : LaunchDeployment) (v : CoinWallet) (coin : Option Coin) : String :=
  s!"<dl class='metric-grid devnet-facts'><div><dt>Wallet</dt><dd>{dep.link "address" v.wallet}</dd></div><div><dt>{dep.solName}</dt><dd>{sol v.sol 4}</dd></div>" ++
  (match coin with
   | some _ => s!"<div><dt>You hold</dt><dd>{match v.tokens with | some t => tokens t | none => "None yet"}</dd></div>"
   | none => "") ++ "</dl>" ++ faucetNote dep v.sol ++
  (match coin with
   | some c =>
     if c.creator == v.wallet && c.fees > 0 then
       s!"<p class='trade-note'>You launched this coin. It has earned {sol c.fees 6} SOL in fees. <button class='text-button' type='button' data-coin-action='claim'>Claim them</button></p>"
     else ""
   | none => "")

def coinWalletJson (form : List (String × String)) : IO String := do
  let wallet := (lookup form "wallet").getD ""
  let curve := (lookup form "curve").getD ""
  let dep ← launchDeployment
  if curve.isEmpty then return coinWalletHtml dep (← readCoinWallet wallet none) none
  let c ← readCoin dep curve
  return coinWalletHtml dep (← readCoinWallet wallet (some c.mint)) (some c)

def tradeBox (dep : LaunchDeployment) (inner : String) (curve : String := "") : String :=
  s!"<div class='panel devnet-wallet' data-coin data-net='{dep.net}'{if curve.isEmpty then "" else s!" data-curve='{curve}'"}>{inner}" ++
  s!"<button class='button-secondary wide' type='button' data-coin-connect>Connect wallet</button>" ++
  "<div data-coin-wallet></div><div data-coin-result></div><p class='trade-error' role='alert' data-coin-error hidden></p></div>"

def unitField (lbl name value unit : String) (placeholder : String := "") : String :=
  s!"<label>{lbl}<span class='unit-input'><input name='{name}' inputmode='decimal' value='{esc value}'{if placeholder.isEmpty then "" else s!" placeholder='{placeholder}'"}><span>{unit}</span></span></label>"

/-- What a visitor must know before real SOL goes in: shown on mainnet until someone outside has reviewed the program. -/
def riskNote (dep : LaunchDeployment) : String :=
  if !dep.mainnet || dep.reviewed then "" else
  "<div class='risk-note' role='note'><strong>Real SOL, and no outside review yet</strong>" ++
  "<p>Lean proves the coin's rules, and the program is tested against them. Nobody outside LeanPad has reviewed the program, and it cannot be changed, so a bug in it could not be fixed. Use only SOL you can afford to lose.</p>" ++
  (if dep.limit == 0 then "" else s!"<p>Until it is reviewed, this site keeps each coin to {sol dep.limit 2} SOL. The program itself has no such limit.</p>") ++ "</div>"

/-- The box a launch or a buy needs ticked while `riskNote` shows. The server refuses either without it. -/
def riskBox (dep : LaunchDeployment) : String :=
  if !dep.mainnet || dep.reviewed then "" else
  "<label class='risk-ack'><input type='checkbox' name='ack' value='1'><span>I know this program is not reviewed and I could lose this SOL</span></label>"

/-- The panel under a certified launch: the same numbers, launched by the visitor's wallet. -/
def launchPanel (r : LaunchResult) (dep : Option LaunchDeployment) : String :=
  if !r.certified then "" else
  let i := r.input
  let hidden := [("name", i.name), ("ticker", i.ticker), ("virtualSol", i.virtualSol), ("virtualTokens", i.virtualTokens),
    ("curveSupply", i.curveSupply), ("poolReserve", i.poolReserve), ("feeBps", i.feeBps), ("graduationSol", i.graduationSol)]
  let fields := String.join (hidden.map fun (k, v) => s!"<input type='hidden' name='{k}' value='{esc v}'>")
  let net := (dep.map (·.net)).getD "devnet"
  "<section class='content-section' id='launch-devnet'>" ++
  sectionHead s!"Launch it on {net}" (s!"These exact numbers, launched by your wallet on LeanPad's launch program on Solana {net}." ++ (if net == "devnet" then " Devnet SOL is free and has no value" else " It spends real SOL")) ++
  (match dep with
  | none => "<div class='panel'><p class='trade-error'>The launch program is not deployed in this build</p></div></section>"
  | some dep =>
  riskNote dep ++
  if dep.limit != 0 && r.launch.graduationSol > dep.maxGraduation then
    let most := sol dep.maxGraduation 2
    let q := "&".intercalate ((hidden.filter (·.1 != "graduationSol")).map fun (k, v) => s!"{k}={urlEncode v}")
    s!"<div class='panel devnet-wallet'><p class='trade-copy'>This coin graduates at {sol r.launch.graduationSol 2} SOL. Until the program is reviewed, a coin launched here graduates at {most} SOL or less.</p><a class='button-primary wide' href='/launch?{esc q}&amp;graduationSol={most}#launch-devnet'>Use {most} SOL and check again {iArrow}</a></div></section>"
  else tradeBox dep (s!"<h3>{esc i.name} · {esc i.ticker}</h3><p class='trade-copy'>Lean checks the launch again, builds the transaction and your wallet signs it. The curve, the mint and its token account all come from your wallet, so it is the only signer.</p>" ++
    s!"<form class='devnet-form'>{fields}" ++ unitField "Buy at launch, optional" "firstBuy" "0" "SOL" ++ riskBox dep ++
    s!"<button class='button-primary wide' type='button' data-coin-action='launch'>Check and launch {iArrow}</button></form>") ++ "</section>")

def coinRow (c : Coin) (name : String × String) : String :=
  let (n, t) := name
  let pct := Launch.progressBps c.launch c.state / 100
  s!"<a class='pad-row coin-row' href='/coin/{c.key}'><span class='row-token'>{avatar t ""}<span><strong>{esc t}</strong><small>{esc n}</small></span></span>" ++
  (if c.migrated then "<span class='pad-progress quiet'>Graduated</span>"
   else s!"<span class='pad-progress'><span class='curve-bar'><i style='width:{pct}%'></i></span><small>{pct}%</small></span>") ++
  s!"<span class='row-num'>{perMillion (Launch.pricePerMillion c.state)}</span><span class='row-num'>{sol c.marketCap}</span>" ++
  s!"<span class='row-num'>{c.trades}</span><span class='pad-verdict {cls (!c.complete || c.migrated)}'>{c.status}</span></a>"

def coinsTable (coins : List (Coin × (String × String))) : String :=
  if coins.isEmpty then "<div class='panel table-state'>No coins yet. Launch the first one</div>" else
  "<div class='panel pad-table'><div class='pad-head coin-row'><span>Coin</span><span>Progress</span><span>Price, per million</span><span>Market cap</span><span>Trades</span><span>Status</span></div>" ++
  String.join (coins.map fun (c, n) => coinRow c n) ++ "</div>"

/-- How the launch program was built and whether it can change, as the deployer recorded and checked it. -/
def programNote (d : LaunchDeployment) : String :=
  (if d.certified then s!", compiled with lean-svm --certify{if d.leanSvm.isEmpty then "" else s!" ({d.leanSvm})"}" else "") ++
  (if d.frozen then ", frozen: nobody can upgrade it" else "")

def coinsSection (r : Except String (Nat × List (Coin × (String × String)))) (dep : Option LaunchDeployment) : String :=
  let mainnet := (dep.map (·.mainnet)).getD false
  let most := (dep.map (·.maxGraduation)).getD 0
  let action := if most == 0 then "<a class='button-primary' href='/launch#launch'>Launch a coin</a>"
    else s!"<a class='button-primary' href='/launch?graduationSol={sol most 2}#launch'>Launch a coin</a>"
  "<section class='content-section' id='coins'>" ++
  (if mainnet then sectionHead "Coins" "Every coin launched on LeanPad's launch program, read from Solana mainnet just now. Prices are in SOL" action
   else sectionHead "Coins on devnet" "Every coin launched on LeanPad's launch program, read from Solana devnet just now. Prices are in devnet SOL, which has no value" action) ++
  (dep.map riskNote).getD "" ++
  (match r with
   | .error e => s!"<div class='panel table-state error'>Solana could not be read: {esc e}</div>"
   | .ok (slot, coins) => coinsTable coins ++
     s!"<p class='footnote'>Slot {commas slot}{match dep with | some d => s!" · program {d.link "address" d.program}{programNote d}" | none => ""}</p>") ++ "</section>"

/-- ProgramData holds `Option<Pubkey>` for the upgrade authority after a 4-byte tag and an 8-byte slot:
    a 0 at byte 12 means nobody can replace the program. -/
def programFrozen (programData : Option Account) : Bool :=
  match programData with
  | some a => decide (a.data.size ≥ 13 && readLE a.data 0 4 == 3 && readLE a.data 12 1 == 0)
  | none => false

/-- What Lean checks on a coin page: the mint and the curve's token account against the curve's state, and the program's upgrade authority. -/
def coinChecks (c : Coin) (mint curveAta programData : Option Account) (rent : Nat) : List (String × String × Bool) :=
  let mintData := (mint.map (·.data)).getD #[]
  let ataBal := (curveAta >>= fun a => tokenBalance a.data)
  [("Nobody can mint more", "mintAuthority = none", decide (mintData.size == 82 && readLE mintData 0 4 == 0)),
   ("Nobody can freeze a holder", "freezeAuthority = none", decide (mintData.size == 82 && readLE mintData 46 4 == 0)),
   ("The supply is what the curve says", s!"{tokens (u64At mintData 36)} = {tokens c.totalSupply}", decide (mintData.size == 82 && u64At mintData 36 == c.totalSupply)),
   ("The curve holds every token it has not sold", s!"{tokens (ataBal.getD 0)} = {tokens c.held}", ataBal == some c.held),
   ("Its SOL covers the reserve and the fees", s!"{sol c.lamports 4} ≥ {sol (rent + c.realSol + c.fees) 4}", decide (rent + c.realSol + c.fees ≤ c.lamports)),
   ("Nobody can change the program", "upgradeAuthority = none", programFrozen programData)]

def coinMain (dep : LaunchDeployment) (c : Coin) (name : String × String) (slot : Nat) (mint curveAta programData : Option Account) (rent : Nat) : String :=
  let (n, t) := name
  let checks := coinChecks c mint curveAta programData rent
  let ok := checks.all (·.2.2)
  let pct := Launch.progressBps c.launch c.state / 100
  let head := s!"<div class='token-head'>{avatar t "" 48}<div><h1>{esc n}</h1><span>{esc t} · {c.status} · {dep.net}</span><code>{c.mint}</code></div></div>"
  let goal := s!"<div class='panel goal devnet-goal'><div class='goal-head'><div class='goal-title'><strong>{if ok then "Checked" else "Not as stated"}</strong><span>slot {commas slot}</span></div><span class='goal-engine'>Lean 4.36.0</span></div><div class='goal-body'>{checkRows checks}" ++
    s!"<div class='goal-target {cls ok}'><code><span class='turnstile'>⊢</span> the chain agrees with the curve</code><strong>{if ok then "Holds" else "Fails"}</strong></div></div>" ++
    (if c.migrated then "" else s!"<div class='coin-progress'><span class='curve-bar'><i style='width:{pct}%'></i></span><small>{sol c.realSol 4} of {sol c.graduationSol 2} SOL · {pct}%</small></div>") ++
    factList [("Price, per million", s!"{perMillion (Launch.pricePerMillion c.state)} SOL"), ("Market cap", s!"{sol c.marketCap 2} SOL"),
      ("SOL in it", s!"{sol c.realSol 4}"), ("Sold", tokens c.sold), ("Trades", toString c.trades), ("Fee", s!"{c.feeBps} bps"),
      ("Fees waiting", s!"{sol c.fees 6} SOL"), ("Burned at migration", tokens c.burned),
      ("Creator", dep.link "address" c.creator), ("Curve", dep.link "address" c.key), ("Program", dep.link "address" dep.program)] ++ "</div>"
  let openNow := !c.complete || c.migrated
  let trade := tradeBox dep (curve := c.key) <|
    s!"<h3>Trade {esc t}</h3><p class='trade-copy'>{if c.migrated then "The curve graduated. Trades now run against its pool, whose liquidity is locked for good." else "Trades run on the curve until it holds its target, then anyone can move it into a pool."}{if dep.mainnet then "" else " Devnet SOL only."}</p>" ++
    (if openNow then
      "<form class='devnet-form'><div class='launch-pair'>" ++ unitField "Buy with" "amount" "0.1" "SOL" ++
      s!"<label>&nbsp;<button class='button-primary wide' type='button' data-coin-action='buy'>Check and buy</button></label></div>{riskBox dep}</form>" ++
      "<form class='devnet-form'><div class='launch-pair'>" ++ unitField "Sell" "amount" "" t "all" ++
      s!"<label>&nbsp;<button class='button-secondary wide' type='button' data-coin-action='sell'>Check and sell</button></label></div></form>"
     else
      s!"<p class='trade-note'>It reached {sol c.graduationSol 2} SOL. Trading pauses until someone moves it into the pool. Anyone can.</p><button class='button-primary wide' type='button' data-coin-action='migrate'>Check and migrate {iArrow}</button>")
  "<div class='content-section back-row'><a class='text-link' href='/coins'>← Coins</a></div>" ++
  s!"<section class='content-section'>{head}{riskNote dep}<div class='devnet-grid'>{goal}{trade}</div></section>"

def coinJson (c : Coin) (name : String × String) : Json :=
  Json.mkObj [("curve", c.key), ("mint", c.mint), ("name", name.1), ("ticker", name.2), ("creator", c.creator), ("status", c.status),
    ("pricePerMillionLamports", Launch.pricePerMillion c.state), ("marketCapLamports", c.marketCap), ("realSolLamports", c.realSol),
    ("graduationLamports", c.graduationSol), ("progressBps", Launch.progressBps c.launch c.state), ("sold", c.sold),
    ("trades", c.trades), ("feeBps", c.feeBps), ("complete", c.complete), ("migrated", c.migrated)]

end Bound.Web
