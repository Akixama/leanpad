import Bound.Web.Coins
import Bound.Sign

/-!
# LeanPad's deployer

Deploys `onchain/build/bound_perp.so` to Solana devnet with the upgradeable loader, then opens one
market on it. With `launch`, deploys `onchain/build/bound_launch.so` instead and runs a test coin
through its whole life: launch, buy, sell, graduation, migration, a pool trade and a fee claim. After
each one Lean reads the curve back from devnet and requires exactly the state `Bound.Launch.apply`
gives. Everything is Lean: the keys, the transactions, the signatures and the checks.

  cd lean; lake build deploy; cd ..
  lean/.lake/build/bin/deploy          (BoundPerp)
  lean/.lake/build/bin/deploy launch   (BoundLaunch)
  lean/.lake/build/bin/deploy launch freeze

`freeze` sets the launch program's upgrade authority to none once the test coin has passed, so nobody
can change the program again, and reads ProgramData back to confirm it. `BOUND_LAUNCH_PROGRAM` names
the program's key file (default `bound_launch-program`); a new name deploys a new program.

  lean/.lake/build/bin/deploy mainnet <your wallet>

`mainnet` puts the launch program that passed on devnet, byte for byte, on Solana mainnet, freezes it,
reads it back, sends what is left to your wallet and writes `onchain/mainnet-launch.json`, which turns the
site's coins to mainnet. It spends real SOL from a key it makes for this alone, in `onchain/.mainnet-keys/`
(or `$BOUND_MAINNET_KEYS`), and asks before it does. If it stops halfway, run it again: it goes on from there.

Run it from the repository root. The devnet keys are devnet-only, in the Solana CLI's format. They live in
`$BOUND_DEVNET_KEYS`, or else in `onchain/.devnet-keys/`, which git ignores. A program that is deployed
is not deployed again, and a market that exists is not made again. What it made goes to `onchain/devnet.json`.

The market: Circle's devnet USDC as collateral, Pyth's sponsored SOL/USD account, and the perps page's
default rules, which Lean checks are `Valid` before anything is sent.
-/

open Lean Bound Bound.Web Bound.Perp Bound.Html

def loader : String := "BPFLoaderUpgradeab1e11111111111111111111111"
def rentSysvar : String := "SysvarRent111111111111111111111111111111111"
def clockSysvar : String := "SysvarC1ock11111111111111111111111111111111"
def devnetUsdc : String := "4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU"
def pythSol : String := "7UVimffxr9ow1uXYxsr4LHAcV58mLzhmwaeKvJ1pjLiE"
def solFeed : String := "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d"

/-- The perps page's default market. -/
def rules : Market :=
  { maxLeverage := 20, maintenanceBps := 250, feeBps := 6, maxProfit := 5, maxConfBps := 100, maxAgeSec := 60, borrowBps := 1 }

def ruleList : List Nat :=
  [rules.maxLeverage, rules.maintenanceBps, rules.feeBps, rules.maxProfit, rules.maxConfBps, rules.maxAgeSec, rules.borrowBps]

def marketSize : Nat := 280
def chunk : Nat := 900

/-! ## Keys -/

structure Key where
  seed : Array UInt8
  pub : Pubkey

def Key.address (k : Key) : String := base58Encode k.pub

def newKey : IO Key := do
  let seed := (← IO.getRandomBytes 32).data
  return ⟨seed, edPublic seed⟩

/-- Set by `mainnet`: every call goes to `BOUND_RPC`, mainnet by default, and the SOL is real. -/
initialize realRef : IO.Ref Bool ← IO.mkRef false

def keysDir : IO System.FilePath := do
  if ← realRef.get then return (← IO.getEnv "BOUND_MAINNET_KEYS").getD "onchain/.mainnet-keys"
  match ← IO.getEnv "BOUND_DEVNET_KEYS" with
  | some d => if d.isEmpty then pure "onchain/.devnet-keys" else pure d
  | none => pure "onchain/.devnet-keys"

/-- A key from `<keys>/<name>.json`, 64 bytes as the Solana CLI writes them, made the first time it is asked for.
    Lean checks that the public half is the one its seed gives. -/
def keypair (name : String) : IO Key := do
  let dir ← keysDir
  let path := dir / s!"{name}.json"
  if ← path.pathExists then
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let bytes := ((arr j).filterMap natOf).map (·.toUInt8)
    unless bytes.size == 64 do throw <| IO.userError s!"{path} is not a 64-byte keypair"
    let k : Key := ⟨bytes.extract 0 32, edPublic (bytes.extract 0 32)⟩
    unless k.pub == bytes.extract 32 64 do throw <| IO.userError s!"{path}: the public key is not the one its seed gives"
    return k
  IO.FS.createDirAll dir
  let k ← newKey
  IO.FS.writeFile path (toJson ((k.seed ++ k.pub).toList.map (·.toNat))).compress
  return k

/-! ## The network -/


def transient (e : IO.Error) : Bool :=
  let m := toString e
  m.startsWith "Could not reach" || (m.splitOn "Upstream returned").length > 1 || (m.splitOn "not JSON").length > 1 || (m.splitOn " returned 429").length > 1 || (m.splitOn " returned 50").length > 1

/-- One RPC call, tried again when the network, not the node, failed. -/
partial def call (method : String) (params : Json) (attempt : Nat := 0) : IO Json := do
  try if ← realRef.get then rpc method params else drpc method params
  catch e =>
    if attempt < 3 && transient e then
      IO.sleep (2000 * (attempt + 1)).toUInt32
      call method params (attempt + 1)
    else throw e

def balance (key : String) : IO Nat := do
  let r ← call "getBalance" (Json.arr #[key, Json.mkObj [("commitment", "confirmed")]])
  return (natOf (r.getObjValD "value")).getD 0

def rent (space : Nat) : IO Nat := do
  return (natOf (← call "getMinimumBalanceForRentExemption" (Json.arr #[space]))).getD 0

/-- The account as devnet reports it, or `null`. -/
def accountInfo (key : String) : IO Json := do
  let r ← call "getAccountInfo" (Json.arr #[key, Json.mkObj [("encoding", "base64"), ("commitment", "confirmed")]])
  return r.getObjValD "value"

def accountData (key : String) : IO (Array UInt8) := do
  let some a := accountOf (← accountInfo key) | throw <| IO.userError s!"{key} does not exist"
  return a.data

def confirm (sig : String) : IO Unit := do
  for _ in [0:90] do
    let r ← call "getSignatureStatuses" (Json.arr #[Json.arr #[sig]])
    let s := (arr (r.getObjValD "value"))[0]?.getD Json.null
    if !s.isNull then
      if !(s.getObjValD "err").isNull then throw <| IO.userError s!"{sig} failed: {(s.getObjValD "err").compress}"
      let c := str s "confirmationStatus"
      if c == "confirmed" || c == "finalized" then return
    IO.sleep 800
  throw <| IO.userError s!"{sig} was not confirmed in time"

/-- 50,000 micro-lamports a unit, so a mainnet block takes the transaction soon. -/
def priorityPrice : IO Ix := do
  return { program := ← keyOf computeBudgetProgram, accounts := [], data := #[3] ++ leBytes 50000 8 }

/-- Compile, sign, send and confirm one transaction. The first key pays; every signer the message names
    must be among `keys`. -/
def send (keys : List Key) (ixs : List Ix) (tip : Bool := true) : IO String := do
  let ixs ← if tip && (← realRef.get) then pure ((← priorityPrice) :: ixs) else pure ixs
  let bh ← call "getLatestBlockhash" (Json.arr #[Json.mkObj [("commitment", "confirmed")]])
  let some hash := base58Decode32 (str (bh.getObjValD "value") "blockhash") | throw <| IO.userError "Solana returned no blockhash"
  let some payer := keys.head? | throw <| IO.userError "No payer"
  let msg := compileMessage payer.pub ixs hash
  let some m := parseMessage msg | throw <| IO.userError "Lean could not read back the message it compiled"
  let mut sigs : Array UInt8 := #[]
  for signer in (m.keys.extract 0 m.numSigners).toList do
    let some k := keys.find? (·.pub == signer) | throw <| IO.userError s!"No key for signer {base58Encode signer}"
    sigs := sigs ++ edSign k.seed msg
  let wire := compactU16 m.numSigners ++ sigs ++ msg
  if wire.size > 1232 then throw <| IO.userError s!"Transaction too large: {wire.size} bytes"
  let r ← call "sendTransaction" (Json.arr #[base64Encode wire, Json.mkObj [("encoding", "base64"), ("preflightCommitment", "confirmed")]])
  let sig := r.getStr?.toOption.getD ""
  confirm sig
  return sig

/-! ## Instructions -/

def createAccount (payer new_ : Pubkey) (lamports space : Nat) (owner : Pubkey) : IO Ix := do
  return { program := ← keyOf systemProgram, accounts := [signerW payer, signerW new_],
           data := leBytes 0 4 ++ leBytes lamports 8 ++ leBytes space 8 ++ owner }

def computeLimit (units : Nat) : IO Ix := do
  return { program := ← keyOf computeBudgetProgram, accounts := [], data := #[2] ++ leBytes units 4 }

def say (s : String) : IO Unit := IO.println s

/-- A JSON object, one field a line in the order given. A string that is itself an object, as
    `jsonObject` writes it, goes in as it is. -/
def jsonObject (fields : List (String × Json)) (indent : String := "  ") : String :=
  let value (v : Json) : String := match v with
    | .str t => if t.startsWith "{" || t.startsWith "[" then t else v.compress
    | _ => v.compress
  "{\n" ++ ",\n".intercalate (fields.map fun (k, v) => indent ++ (Json.str k).compress ++ ": " ++ value v) ++
    "\n" ++ (indent.drop 2).toString ++ "}"

/-! ## The program -/

/-- Deploy `so` through a buffer, with room to grow to twice its size. A program that is deployed
    is left as it is, and the answer is "". -/
def deployProgram (payer program : Key) (so : Array UInt8) : IO String := do
  let me := payer.pub
  let ldr ← keyOf loader
  let some (programData, _) := findProgramAddress [program.pub] ldr | throw <| IO.userError "No ProgramData address"
  if !(← accountInfo program.address).isNull then
    say "program already deployed; leaving it as it is"
    return ""
  let buffer ← newKey
  let space := 37 + so.size
  let initBuffer : Ix := { program := ldr, accounts := [metaW buffer.pub, metaR me], data := leBytes 0 4 }
  let sig ← send [payer, buffer] [← createAccount me buffer.pub (← rent space) space ldr, initBuffer]
  say s!"buffer {buffer.address} ({sig})"
  let stdout ← IO.getStdout
  for n in [0:(so.size + chunk - 1) / chunk] do
    let part := so.extract (n * chunk) (n * chunk + chunk)
    let write : Ix := { program := ldr, accounts := [metaW buffer.pub, signerW me], data := leBytes 1 4 ++ leBytes (n * chunk) 4 ++ leBytes part.size 8 ++ part }
    let _ ← send [payer] [write]
    stdout.putStr s!"\rwrote {n * chunk + part.size} of {so.size} bytes"
    stdout.flush
  say ""
  let sysvars := [metaR (← keyOf rentSysvar), metaR (← keyOf clockSysvar), metaR (← keyOf systemProgram)]
  let accounts := [signerW me, metaW programData, metaW program.pub, metaW buffer.pub] ++ sysvars ++ [signerW me]
  let deploy : Ix := { program := ldr, accounts := accounts, data := leBytes 2 4 ++ leBytes (2 * so.size) 8 }
  let tx ← send [payer, program] [← computeLimit 400000, ← createAccount me program.pub (← rent 36) 36 ldr, deploy]
  say s!"deployed ({tx})"
  return tx

/-- The program account is executable and ProgramData holds exactly `so` after its 45-byte header. -/
def verifyProgram (program : Key) (programData : Pubkey) (so : Array UInt8) : IO Bool := do
  let info ← accountInfo program.address
  unless (info.getObjValAs? Bool "executable").toOption == some true do
    IO.eprintln "The program account is not executable"; return false
  let onChain ← accountData (base58Encode programData)
  unless onChain.extract 45 (45 + so.size) == so do
    IO.eprintln "The program on chain is not the file that was deployed"; return false
  return true

/-! ## BoundLaunch: the program and a test coin's whole life -/

/-- The test coin: the page's default curve, graduating at half a devnet SOL so one run reaches the pool. -/
def testLaunch : Bound.Launch.Launch :=
  { virtualSol := 30000000000, virtualTokens := 1073000000000000, curveSupply := 793100000000000,
    poolReserve := 279900000000000, feeBps := 100, graduationSol := 500000000 }

/-- The state the model and the chain must agree on. The vault is the account's lamports, which the
    curve's rent also counts, so it is left out. -/
def sameState (a b : Bound.Launch.State) : Bool :=
  a.vSol == b.vSol && a.vTok == b.vTok && a.realSol == b.realSol && a.sold == b.sold && a.held == b.held &&
  a.burned == b.burned && a.fees == b.fees && a.complete == b.complete && a.migrated == b.migrated

def readCurve (dep : LaunchDeployment) (curve : Pubkey) : IO Coin := readCoin dep (base58Encode curve)

/-- ProgramData's upgrade authority: `none` once the program is frozen. Bytes 12..45 are bincode's
    `Option<Pubkey>` after the 4-byte state tag and the 8-byte slot. -/
def upgradeAuthority (programData : Pubkey) : IO (Option String) := do
  let d ← accountData (base58Encode programData)
  if byteAt d 12 == 0 then return none
  return some (base58Encode (d.extract 13 45))

/-- The upgradeable loader's SetAuthority with no new authority: the program can never change again. -/
def freezeProgram (payer : Key) (programData : Pubkey) : IO String := do
  let ldr ← keyOf loader
  send [payer] [{ program := ldr, accounts := [metaW programData, signerW payer.pub], data := leBytes 4 4 }]

def launchMain (freeze : Bool) : IO UInt32 := do
  unless decide testLaunch.Valid do
    IO.eprintln "The test coin's numbers are not Valid"; return 1
  let soPath : System.FilePath := "onchain/build/bound_launch.so"
  unless ← soPath.pathExists do
    IO.eprintln "onchain/build/bound_launch.so is missing: run onchain/check.sh from the repository root first"; return 1
  let so := (← IO.FS.readBinFile soPath).data
  let payer ← keypair "payer"
  let program ← keypair ((← IO.getEnv "BOUND_LAUNCH_PROGRAM").getD "bound_launch-program")
  let ldr ← keyOf loader
  say s!"deployer (devnet only) {payer.address}"
  say s!"program                {program.address}"
  let lamports ← balance payer.address
  say s!"balance                {decimal lamports 9 4} SOL"
  if lamports < 1000000000 then
    IO.eprintln s!"Send about 1 devnet SOL to {payer.address} (for example from faucet.solana.com) and run this again."
    return 2
  let some (programData, _) := findProgramAddress [program.pub] ldr | throw <| IO.userError "No ProgramData address"
  let deployTx ← deployProgram payer program so
  unless ← verifyProgram program programData so do return 1
  say "on chain: executable, and its bytes are build/bound_launch.so"

  let dep : LaunchDeployment := { program := program.address, programData := base58Encode programData, soSha256 := toHex (sha256 so), soBytes := so.size }
  let path : System.FilePath := "onchain/devnet-launch.json"
  let saved ← if ← path.pathExists then pure ((Json.parse (← IO.FS.readFile path)).toOption.getD Json.null) else pure Json.null
  -- A record of another program says nothing about this one.
  let old := if str saved "programId" == program.address then saved else Json.null
  let mut testCoin := str old "testCoin"
  let mut steps : Array Json := arr (old.getObjValD "testRun")
  if testCoin.isEmpty then
    -- The whole life of one coin. After each step Lean reads the curve and requires the model's state.
    let me := payer.pub
    let seed ← randomHex 8
    let k ← newCoinKeys program.pub me seed
    let l := testLaunch
    let mut s := Bound.Launch.start l
    let mut log : Array Json := #[]
    let check (what : String) (expected : Bound.Launch.State) (sig : String) : IO Bound.Launch.State := do
      let c ← readCurve dep k.curve
      unless sameState c.state expected do
        throw <| IO.userError s!"{what}: the curve on devnet is not the state Bound.Launch.apply gives\n chain {repr c.state}\n model {repr expected}"
      say s!"{what}: chain = model ({sig})"
      return c.state
    let rents := (← rent 224, ← rent 82, ← rent 165)
    let sig ← send [payer] ((← launchIxs me k seed l "Devnet test coin" "LPTEST" rents))
    s ← check "launch" s sig
    log := log.push (Json.mkObj [("step", "launch"), ("tx", sig)])
    testCoin := base58Encode k.curve
    -- buy on the curve
    let buyStep (what : String) (lamportsIn : Nat) (first : Bool) (s : Bound.Launch.State) : IO (Bound.Launch.State × String) := do
      let (_, out) := Bound.Launch.quoteBuy l s lamportsIn
      let some next := Bound.Launch.step l s (.buy lamportsIn out) | throw <| IO.userError s!"{what}: step refuses it"
      let sig ← send [payer] (← buyIxs me k first lamportsIn out)
      return (← check what next sig, sig)
    let (s1, t1) ← buyStep "buy 0.35 SOL" 350000000 true s
    s := s1; log := log.push (Json.mkObj [("step", "buy"), ("tx", t1)])
    -- sell half of it back
    let held := (← readCoinWallet payer.address (some (base58Encode k.mint))).tokens.getD 0
    let t := held / 2
    let gross := Bound.Launch.sellGross s t
    let net := gross - Bound.Launch.feeOf gross l.feeBps
    let some afterSell := Bound.Launch.step l s (.sell t net) | throw <| IO.userError "sell: step refuses it"
    let t2 ← send [payer] [← sellIx me k t net]
    s ← check s!"sell {t} raw" afterSell t2
    log := log.push (Json.mkObj [("step", "sell"), ("tx", t2)])
    -- a refused trade: asking for one more token than the curve gives sends nothing
    let (_, out) := Bound.Launch.quoteBuy l s 1000000
    unless (Bound.Launch.step l s (.buy 1000000 (out + 1))).isNone do throw <| IO.userError "step should refuse a min above the output"
    say "a min one above the output: step refuses it, so nothing is sent"
    -- graduate
    let (s3, t3) ← buyStep "buy 0.35 SOL, graduates" 350000000 false s
    s := s3; log := log.push (Json.mkObj [("step", "buy"), ("tx", t3)])
    unless s.complete do throw <| IO.userError "the curve should have graduated"
    -- migrate
    let some afterMigrate := Bound.Launch.step l s .migrate | throw <| IO.userError "migrate: step refuses it"
    let t4 ← send [payer] [← migrateIx k]
    s ← check "migrate" afterMigrate t4
    log := log.push (Json.mkObj [("step", "migrate"), ("tx", t4)])
    -- a pool trade
    let (s5, t5) ← buyStep "buy 0.01 SOL in the pool" 10000000 false s
    s := s5; log := log.push (Json.mkObj [("step", "buy"), ("tx", t5)])
    -- the creator's fees
    let some afterClaim := Bound.Launch.step l s .claim | throw <| IO.userError "claim: step refuses it"
    let t6 ← send [payer] [claimIx me k]
    s ← check "claim" afterClaim t6
    log := log.push (Json.mkObj [("step", "claim"), ("tx", t6)])
    steps := log
    say s!"test coin {testCoin}: every step on devnet matched Bound.Launch.apply"

  let mut freezeTx := str old "freezeTx"
  if freeze then
    if (← upgradeAuthority programData).isNone then say "already frozen"
    else
      freezeTx ← freezeProgram payer programData
      say s!"froze the program ({freezeTx})"
  let authority ← upgradeAuthority programData
  say s!"upgrade authority: {authority.getD "none, frozen"}"

  let record : List (String × Json) := [("cluster", "devnet"), ("programId", program.address), ("programData", base58Encode programData),
    ("upgradeAuthority", match authority with | some a => Json.str a | none => Json.null), ("frozen", authority.isNone),
    ("freezeTx", if freezeTx.isEmpty then Json.null else Json.str freezeTx), ("certified", (← IO.getEnv "BOUND_CERTIFIED") == some "1"),
    ("leanSvm", (← IO.getEnv "BOUND_LEAN_SVM").getD ""), ("soSha256", toHex (sha256 so)), ("soBytes", so.size),
    ("deployTx", if deployTx.isEmpty then old.getObjValD "deployTx" else deployTx), ("testCoin", testCoin),
    ("testRun", .str ("[" ++ ", ".intercalate (steps.toList.map Json.compress) ++ "]"))]
  IO.FS.writeFile path (jsonObject record ++ "\n")
  say "wrote onchain/devnet-launch.json"
  return 0

/-! ## Mainnet -/

def mainnetGenesis : String := "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"

/-- What this site lets one coin hold until someone outside has reviewed the program. -/
def firstLimit : Nat := 10000000000

/-- Send again when a transaction is dropped. Only for one that is harmless to repeat. -/
def sendAgain (keys : List Key) (ixs : List Ix) : Nat → IO String
  | 0 => send keys ixs
  | n + 1 => do try send keys ixs catch _ => sendAgain keys ixs n

/-- Deploy so through a buffer whose key is kept on disk, so a run that stops halfway goes on from
    the bytes already written and no SOL is left behind. The program gets no room to grow: it is frozen next. -/
def deployKept (payer program : Key) (programData : Pubkey) (so : Array UInt8) : IO String := do
  let me := payer.pub
  let ldr ← keyOf loader
  let buffer ← keypair "launch-buffer"
  if (← accountInfo buffer.address).isNull then
    let space := 37 + so.size
    let initBuffer : Ix := { program := ldr, accounts := [metaW buffer.pub, metaR me], data := leBytes 0 4 }
    let _ ← send [payer, buffer] [← createAccount me buffer.pub (← rent space) space ldr, initBuffer]
  say s!"buffer {buffer.address}"
  let stdout ← IO.getStdout
  let written ← accountData buffer.address
  unless written.size == 37 + so.size do throw <| IO.userError "The buffer is not the size of this program"
  for n in [0:(so.size + chunk - 1) / chunk] do
    let part := so.extract (n * chunk) (n * chunk + chunk)
    if written.extract (37 + n * chunk) (37 + n * chunk + part.size) != part then
      let write : Ix := { program := ldr, accounts := [metaW buffer.pub, signerW me], data := leBytes 1 4 ++ leBytes (n * chunk) 4 ++ leBytes part.size 8 ++ part }
      let _ ← sendAgain [payer] [write] 4
    stdout.putStr s!"\rwrote {n * chunk + part.size} of {so.size} bytes"
    stdout.flush
  say ""
  unless (← accountData buffer.address).extract 37 (37 + so.size) == so do
    throw <| IO.userError "The buffer does not hold the program yet. Run this again"
  let sysvars := [metaR (← keyOf rentSysvar), metaR (← keyOf clockSysvar), metaR (← keyOf systemProgram)]
  let accounts := [signerW me, metaW programData, metaW program.pub, metaW buffer.pub] ++ sysvars ++ [signerW me]
  let deploy : Ix := { program := ldr, accounts := accounts, data := leBytes 2 4 ++ leBytes so.size 8 }
  let tx ← send [payer, program] [← computeLimit 400000, ← createAccount me program.pub (← rent 36) 36 ldr, deploy]
  say s!"deployed ({tx})"
  return tx

def mainnetMain (home : Option String) : IO UInt32 := do
  realRef.set true
  -- A rehearsal runs every step against another cluster, named by BOUND_RPC.
  let rehearsal := (← IO.getEnv "BOUND_REHEARSAL") == some "1"
  let genesis := (← call "getGenesisHash" (Json.arr #[])).getStr?.toOption.getD ""
  if rehearsal == (genesis == mainnetGenesis) then
    IO.eprintln (if rehearsal then "A rehearsal must not run on mainnet: set BOUND_RPC to another cluster" else "BOUND_RPC is not a mainnet node"); return 1
  if let some h := home then
    if (base58Decode32 h).isNone then IO.eprintln s!"{h} is not a Solana address"; return 1
  let soPath : System.FilePath := "onchain/build/bound_launch.so"
  unless ← soPath.pathExists do
    IO.eprintln "onchain/build/bound_launch.so is missing: run onchain/check.sh from the repository root first"; return 1
  let so := (← IO.FS.readBinFile soPath).data
  let tested := (Json.parse (← IO.FS.readFile "onchain/devnet-launch.json")).toOption.getD Json.null
  unless str tested "soSha256" == toHex (sha256 so) && tested.getObjValD "frozen" == Json.bool true && (arr (tested.getObjValD "testRun")).size > 0 do
    IO.eprintln "build/bound_launch.so is not the program whose test coin passed on devnet"; return 1
  let payer ← keypair "deployer"
  let program ← keypair "bound_launch-program"
  let ldr ← keyOf loader
  let some (programData, _) := findProgramAddress [program.pub] ldr | throw <| IO.userError "No ProgramData address"
  let lamports ← balance payer.address
  say s!"network   {if rehearsal then "REHEARSAL, not mainnet" else "Solana mainnet, real SOL"}"
  say s!"deployer  {payer.address}, {decimal lamports 9 5} SOL"
  say s!"program   {program.address}"
  let there := !(← accountInfo program.address).isNull
  let mut deployTx := ""
  let mut freezeTx := ""
  let done ← if there then pure (← upgradeAuthority programData).isNone else pure false
  if !done then
    if !there then
      let started := !(← accountInfo (← keypair "launch-buffer").address).isNull
      let hold ← rent (45 + so.size)
      let need := (if started then 0 else hold) + (← rent 36) + 1500000
      if lamports < need then
        say s!"\nSend {decimal (need + 999999) 9 3} SOL or a little more to\n\n  {payer.address}\n\nfrom your wallet, then run this again. What is left comes back to {home.getD "the wallet you name after mainnet"}."
        return 2
      say s!"\nThis deploys the {so.size} byte launch program and freezes it for good. It costs about {decimal ((← rent (45 + so.size)) + (← rent 36)) 9 3} SOL, and that SOL cannot be taken back out."
    else say "\nThe program is deployed. This freezes it for good."
    IO.print "Type deploy to go on: "
    (← IO.getStdout).flush
    let answer := (← (← IO.getStdin).getLine).trimAscii.toString
    unless answer == "deploy" do say "Stopped. Nothing was sent."; return 3
    if !there then deployTx ← deployKept payer program programData so
    unless ← verifyProgram program programData so do return 1
    say "on chain: executable, and its bytes are build/bound_launch.so"
    freezeTx ← freezeProgram payer programData
    say s!"froze the program ({freezeTx})"
  unless ← verifyProgram program programData so do return 1
  unless (← upgradeAuthority programData).isNone do IO.eprintln "The program is not frozen. Run this again"; return 1
  say "on chain: the program that passed on devnet, frozen"
  let path ← mainnetRecord
  let old ← if ← path.pathExists then pure ((Json.parse (← IO.FS.readFile path)).toOption.getD Json.null) else pure Json.null
  let keep (k fresh : String) : Json := if fresh.isEmpty then old.getObjValD k else fresh
  let record : List (String × Json) := [("cluster", if rehearsal then "rehearsal" else "mainnet"), ("programId", program.address), ("programData", base58Encode programData),
    ("upgradeAuthority", Json.null), ("frozen", true), ("reviewed", false), ("limitLamports", firstLimit),
    ("freezeTx", keep "freezeTx" freezeTx), ("certified", tested.getObjValD "certified"), ("leanSvm", tested.getObjValD "leanSvm"),
    ("soSha256", toHex (sha256 so)), ("soBytes", so.size), ("deployTx", keep "deployTx" deployTx)]
  IO.FS.writeFile path (jsonObject record ++ "\n")
  say s!"wrote {path}"
  if let some h := home then
    let left ← balance payer.address
    if left > 5000 then
      let back : Ix := { program := ← keyOf systemProgram, accounts := [signerW payer.pub, metaW (← keyOf h)], data := leBytes 2 4 ++ leBytes (left - 5000) 8 }
      let tx ← send [payer] [back] (tip := false)
      say s!"sent {decimal (left - 5000) 9 5} SOL back to {h} ({tx})"
  return 0

/-! ## The run -/

def perpMain : IO UInt32 := do
  unless (validChecks rules).all id do
    IO.eprintln "The market's rules are not Valid"; return 1
  let soPath : System.FilePath := "onchain/build/bound_perp.so"
  unless ← soPath.pathExists do
    IO.eprintln "onchain/build/bound_perp.so is missing: run onchain/check.sh from the repository root first"; return 1
  let so := (← IO.FS.readBinFile soPath).data
  let payer ← keypair "payer"
  let program ← keypair "bound_perp-program"
  let market ← keypair "bound_perp-market"
  let vault ← keypair "bound_perp-vault"
  let me := payer.pub
  let ldr ← keyOf loader
  let token ← keyOf tokenProgram
  let usdc ← keyOf devnetUsdc
  say s!"deployer (devnet only) {payer.address}"
  say s!"program                {program.address}"

  -- 1. Devnet SOL, when the deployer is short of it
  let mut lamports ← balance payer.address
  if lamports < 1000000000 then
    try
      let r ← call "requestAirdrop" (Json.arr #[payer.address, (2000000000 : Nat)])
      confirm (r.getStr?.toOption.getD "")
      lamports ← balance payer.address
    catch e =>
      IO.eprintln s!"The devnet faucet refused: {e}\nSend devnet SOL to {payer.address} (for example from faucet.solana.com) and run this again."
      return 2
  say s!"balance                {decimal lamports 9 4} SOL"

  let some (programData, _) := findProgramAddress [program.pub] ldr | throw <| IO.userError "No ProgramData address"
  let deployTx ← deployProgram payer program so
  unless ← verifyProgram program programData so do return 1
  say "on chain: executable, and its bytes are build/bound_perp.so"

  -- 3. One market: devnet USDC, Pyth SOL/USD, the page's default rules
  let some (pda, bump) := findProgramAddress ["bprp".toUTF8.data, market.pub] program.pub | throw <| IO.userError "No market PDA"
  let feed := (ofHex solFeed).getD #[]
  let mut marketTx := ""
  if !(← accountInfo market.address).isNull then
    say "market already exists"
  else
    -- InitializeAccount3: the vault belongs to the market's PDA
    let initVault : Ix := { program := token, accounts := [metaW vault.pub, metaR usdc], data := #[18] ++ pda }
    let initData := #[0, bump.toUInt8] ++ feed ++ ruleList.foldl (fun acc v => acc ++ leBytes v 8) #[]
    let initMarket : Ix := { program := program.pub, accounts := [signerW me, metaW market.pub, metaR pda, metaR usdc, metaR vault.pub, metaR token], data := initData }
    let createMarket ← createAccount me market.pub (← rent marketSize) marketSize program.pub
    let createVault ← createAccount me vault.pub (← rent 165) 165 token
    marketTx ← send [payer, market, vault] [createMarket, createVault, initVault, initMarket]
    say s!"market {market.address} ({marketTx})"
  let m ← accountData market.address
  let some live := decodeMarket m | do IO.eprintln "The market on devnet could not be decoded"; return 1
  unless live.rules == rules && live.feed == solFeed && live.mint == devnetUsdc && live.pda == base58Encode pda do
    IO.eprintln "The market on devnet does not have the rules it was made with"; return 1
  say s!"market on chain: initialized, SOL/USD, rules {ruleList}"

  -- 4. The record the perps page reads; the first run's transactions are kept
  let path : System.FilePath := "onchain/devnet.json"
  let old ← if ← path.pathExists then pure ((Json.parse (← IO.FS.readFile path)).toOption.getD Json.null) else pure Json.null
  let ruleJson : List (String × Json) := [("maxLeverage", rules.maxLeverage), ("maintenanceBps", rules.maintenanceBps), ("feeBps", rules.feeBps), ("maxProfit", rules.maxProfit), ("maxConfBps", rules.maxConfBps), ("maxAgeSec", rules.maxAgeSec), ("borrowBps", rules.borrowBps)]
  let keep (k fresh : String) : Json := if fresh.isEmpty then old.getObjValD k else fresh
  let record : List (String × Json) := [("cluster", "devnet"), ("programId", program.address), ("programData", base58Encode programData),
    ("upgradeAuthority", payer.address), ("soSha256", toHex (sha256 so)), ("soBytes", so.size),
    ("market", market.address), ("marketPda", base58Encode pda), ("vault", vault.address), ("mint", devnetUsdc),
    ("pyth", pythSol), ("feed", solFeed),
    ("rules", .str (jsonObject ruleJson "    ")),
    ("deployTx", keep "deployTx" deployTx), ("marketTx", keep "marketTx" marketTx)]
  IO.FS.writeFile path (jsonObject record ++ "\n")
  say "wrote onchain/devnet.json"
  return 0

def main (args : List String) : IO UInt32 :=
  match args with
  | ["launch"] => launchMain false
  | ["launch", "freeze"] => launchMain true
  | ["mainnet"] => mainnetMain none
  | ["mainnet", home] => mainnetMain (some home)
  | _ => perpMain
