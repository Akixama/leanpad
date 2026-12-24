import Std.Http
import Bound.Web.Coins
import Bound.Web.Style
import Bound.Web.Api

/-!
# LeanPad's web server

A native Lean program. It answers every page, form and API call itself, serves the stylesheet and
the wallet script from `static/`, and keeps the trader's rules in a cookie. Run it from the
repository root:

  lake build            (in lean/)
  lean/.lake/build/bin/bound
-/

open Std.Http Std.Async Lean Bound Bound.Web Bound.Html

/-- What a route answers, before it becomes an HTTP response. -/
inductive Out where
  | page (status : Nat) (html : String)
  | json (status : Nat) (body : String)
  | redirect (to : String) (cookie : String)
  | file (contentType : String) (bytes : ByteArray)
  | text (status : Nat) (body : String)
  /-- JSON from the public API: any site may read it. -/
  | api (status : Nat) (body : String)

def respond : Out → ContextAsync (Response Body.Any)
  | .page s h => (statusOf s |>.header! "Cache-Control" "no-store").html h
  | .json s b => (statusOf s |>.header! "Cache-Control" "no-store").json b
  | .text s b => (statusOf s).text b
  | .api s b => (statusOf s |>.header! "Access-Control-Allow-Origin" "*" |>.header! "Cache-Control" "public, max-age=15").json b
  | .redirect to cookie =>
    (Response.withStatus .seeOther |>.header! "Location" to |>.header! "Set-Cookie" cookie).text ""
  | .file ty bytes => (Response.ok |>.header! "Content-Type" ty |>.header! "Cache-Control" (if ty.startsWith "font/" then "max-age=86400" else "no-cache")).fromBytes bytes
where
  statusOf : Nat → Response.Builder
    | 200 => Response.ok
    | 400 => Response.badRequest
    | 404 => Response.notFound
    | _ => Response.withStatus .badGateway

def rulesCookie := "bound-rules"

def cookieRules (cookie : String) : Rules :=
  match (cookie.splitOn ";").map (·.trimAscii.toString) |>.find? (·.startsWith s!"{rulesCookie}=") with
  | some kv => Rules.decode (kv.drop (rulesCookie.length + 1)).toString
  | none => {}

/-- Run an action, turning its failure into a message instead of a dropped connection. -/
def attempt {α : Type} (x : IO α) : IO (Except String α) := do
  try return .ok (← x) catch e => return .error (toString e)

def staticTypes : List (String × String) :=
  [(".css", "text/css; charset=utf-8"), (".js", "text/javascript; charset=utf-8"), (".svg", "image/svg+xml"),
   (".woff2", "font/woff2")]

def serveStatic (name : String) : IO Out := do
  let safe := !name.isEmpty && name.all (fun c => c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '/') && (name.splitOn "..").length == 1
  let some (_, ty) := staticTypes.find? (fun (ext, _) => name.endsWith ext) | return .text 404 "Not found"
  let path : System.FilePath := "static" / name
  if !safe || !(← path.pathExists) then return .text 404 "Not found"
  return .file ty (← IO.FS.readBinFile path)

def readSource (path : String) : IO String := do
  try IO.FS.readFile path catch _ => pure s!"-- {path} is not in this checkout"

/-- The proof audit and the sample launch take Lean a while the first time. The home page shows
    them once a background task has them, and never waits. -/
initialize auditState : IO.Ref (Option (Except String Json)) ← IO.mkRef none
initialize sampleLaunch : IO.Ref (Option (Except String LaunchResult)) ← IO.mkRef none

def stillChecking {α : Type} (r : Option (Except String α)) (what : String) : Except String α :=
  r.getD (.error s!"Lean is still {what}. Reload in a few seconds")

def ctxOf (rules : Rules) (path : String) (live : Bool) : IO Ctx := return { rules, live, now := ← wallMs, path }

def home (rules : Rules) (q : List (String × String)) (path : String) : IO Out := do
  let get k := (lookup q k).getD ""
  let feedR ← attempt feed
  let (pairs, age) := match feedR with | .ok f => f | .error _ => (#[], 0)
  let feedError := match feedR with | .ok _ => none | .error e => some e
  let query := get "q"
  let selected :=
    if validMint (get "mint") then get "mint"
    else if validMint query.trimAscii.toString then query.trimAscii.toString
    else match (pairs.qsort (fun a b => a.createdAt > b.createdAt)).find? (matchesQuery query) with
      | some p => p.mint
      | none => ""
  -- The goal view and the launchpad table read the chain at the same time.
  let decisionT ← IO.asTask (if selected.isEmpty then throw (IO.userError "No token selected") else decision rules selected)
  let curvesT ← IO.asTask (curveRows rules pairs)
  let launchR := stillChecking (← sampleLaunch.get) "checking the sample launch"
  let auditR := stillChecking (← auditState.get) "auditing the proofs"
  let report ← onchainReport
  let texts ← sourceFiles.mapM fun (p, _, _) => readSource p
  let decisionR := match decisionT.get with | .ok d => .ok d | .error e => .error (toString e)
  let curvesR := match curvesT.get with | .ok r => .ok r | .error e => .error (toString e)
  let c ← ctxOf rules path feedR.toBool
  let main := desk c pairs feedError query selected decisionR ++
    feedSection c pairs age feedError (get "find") (if (get "sort").isEmpty then "recent" else get "sort") (get "all" == "1") ++
    launchpadsSection curvesR ++
    launchSection {} launchR auditR.toOption report (← onMainnet) ++ methodSection ++ proofsSection auditR ++ apiSection ++
    sourceSection texts ++ venuesSection pairs ++ limitsSection (← onMainnet)
  return .page 200 (layout c "LeanPad · Lean checks the mint before your wallet signs" main)

def launchPage (rules : Rules) (q : List (String × String)) (path : String) : IO Out := do
  let d : LaunchInput := {}
  let get k dflt := (lookup q k).getD dflt
  let input : LaunchInput := { name := get "name" d.name, ticker := get "ticker" d.ticker, virtualSol := get "virtualSol" d.virtualSol, virtualTokens := get "virtualTokens" d.virtualTokens, curveSupply := get "curveSupply" d.curveSupply, poolReserve := get "poolReserve" d.poolReserve, feeBps := get "feeBps" d.feeBps, graduationSol := get "graduationSol" d.graduationSol, buySol := get "buySol" d.buySol }
  let result ← attempt (launchCheck input)
  let shown := match result with | .ok r => r.input | .error _ => input
  let auditR ← attempt proofAudit
  let c ← ctxOf rules path true
  let dep ← readLaunchDeployment
  let main := "<div class='content-section back-row'><a class='text-link' href='/'>← LeanPad</a></div>" ++
    launchSection shown result auditR.toOption (← onchainReport) (← onMainnet) ++
    (match result with | .ok r => launchPanel r dep | .error _ => "")
  return .page 200 (layout c "LeanPad · Launch check" main (script := true))

/-- Every coin on the launch program, named from its launch memo. -/
def namedCoins : IO (Nat × List (Coin × (String × String))) := do
  let (slot, coins) ← listCoins (← launchDeployment)
  let named ← (coins.take 60).mapM fun c => do pure (c, ← coinNameOr c.key)
  return (slot, named)

def coinsPage (rules : Rules) (path : String) : IO Out := do
  let listed ← attempt namedCoins
  let c ← ctxOf rules path true
  return .page 200 (layout c (if ← onMainnet then "LeanPad · Coins" else "LeanPad · Coins on devnet") (coinsSection listed (← readLaunchDeployment)))

def coinPage (rules : Rules) (key : String) (path : String) : IO Out := do
  let c ← ctxOf rules path true
  let r ← attempt do
    let dep ← launchDeployment
    let coin ← readCoin dep key
    let (slot, accts) ← devnetAccounts #[coin.mint, coin.curveAta, dep.programData] 0 launchCall
    let name ← coinNameOr key
    pure (name, coinMain dep coin name slot (accts[0]?.join) (accts[1]?.join) (accts[2]?.join) (← rentFor 224 launchCall))
  match r with
  | .ok ((n, t), html) => return .page 200 (layout c s!"{esc t} · {esc n} · LeanPad" html (script := true))
  | .error e => return .page 404 (layout c "Coin · LeanPad" s!"<div class='content-section back-row'><a class='text-link' href='/coins'>← Coins</a></div><section class='content-section'><div class='panel table-state error'>{esc e}</div></section>")

def perpsPage (rules : Rules) (q : List (String × String)) (path : String) : IO Out := do
  let d : PerpInput := {}
  let get k dflt := (lookup q k).getD dflt
  let input : PerpInput := { market := get "market" d.market, side := get "side" d.side, collateral := get "collateral" d.collateral, leverage := get "leverage" d.leverage, pool := get "pool" d.pool, maxLeverage := get "maxLeverage" d.maxLeverage, maintenanceBps := get "maintenanceBps" d.maintenanceBps, feeBps := get "feeBps" d.feeBps, maxProfit := get "maxProfit" d.maxProfit, maxConfBps := get "maxConfBps" d.maxConfBps, maxAgeSec := get "maxAgeSec" d.maxAgeSec, borrowBps := get "borrowBps" d.borrowBps }
  let result ← attempt (perpCheck input)
  let auditR ← attempt proofAudit
  let c ← ctxOf rules path true
  let live ← attempt readLive
  return .page 200 (layout c "LeanPad · Perps" (perpsMain result input auditR.toOption (← onchainReport "perp_report.json") (devnetSection live)) (script := true))

def buyRequest (q : List (String × String)) (mint : String) (wallet : Option String) : Except String BuyRequest := do
  let get k dflt := (lookup q k).getD dflt
  let lamports ← parseScaled (get "amount" "0.01") 9
  let slippage ← parseScaled (get "slippage" "100") 0
  let fee ← parseScaled (get "fee" "50") 0
  pure { mint, lamports, slippageBps := slippage, maxFeeBps := fee, wallet }

def tokenRoute (rules : Rules) (mint : String) (q : List (String × String)) (path : String) : IO Out := do
  let d ← attempt (decision rules mint)
  let form : BuyForm := { amount := (lookup q "amount").getD "0.01", slippage := (lookup q "slippage").getD "100", fee := (lookup q "fee").getD "50" }
  let quote ← if lookup q "quote" == some "1" then
      match buyRequest q mint none with
      | .ok r => pure (some (← attempt (checkBuy rules r)))
      | .error e => pure (some (.error e))
    else pure none
  let c ← ctxOf rules path true
  let title := match d with | .ok d => s!"{(d.facts.pair.map (·.symbol)).getD "Mint"} · LeanPad" | .error _ => "Mint · LeanPad"
  return .page 200 (layout c title (tokenPage c mint d form quote) (script := true))

def jsonOut (fields : List (String × Json)) : Out := .json 200 (Json.mkObj fields).compress
def jsonError (e : String) : Out := .json 400 (Json.mkObj [("error", e)]).compress

def prepare (rules : Rules) (form : List (String × String)) : IO Out := do
  let mint := (lookup form "mint").getD ""
  let wallet := (lookup form "wallet").getD ""
  if (base58Decode32 wallet).isNone then return jsonError "Connect a valid Solana wallet"
  match buyRequest form mint (some wallet) with
  | .error e => return jsonError e
  | .ok r => match ← attempt (checkBuy rules r) with
    | .error e => return jsonError e
    | .ok b => return jsonOut [("approved", b.approved), ("id", b.id), ("transaction", b.transaction),
        ("html", preparedHtml b)]

def execute (form : List (String × String)) : IO Out := do
  match ← attempt (executeBuy ((lookup form "id").getD "") ((lookup form "signed").getD "")) with
  | .error e => return jsonError e
  | .ok x => return jsonOut [("status", x.status), ("signature", x.signature), ("html", executedHtml x)]

def perpWallet (form : List (String × String)) : IO Out := do
  match ← attempt (do let l ← readLive; pure (walletHtml l (← readWallet l ((lookup form "wallet").getD "")))) with
  | .error e => return jsonError e
  | .ok html => return jsonOut [("html", html)]

def perpPrepare (form : List (String × String)) : IO Out := do
  match ← attempt (preparePerp form) with
  | .error e => return jsonError e
  | .ok p => return jsonOut [("approved", p.approved), ("id", p.id), ("transaction", p.transaction), ("html", preparedPerpHtml p)]

def perpExecute (form : List (String × String)) : IO Out := do
  match ← attempt (executePerp ((lookup form "id").getD "") ((lookup form "signed").getD "")) with
  | .error e => return jsonError e
  | .ok x => return jsonOut [("status", x.status), ("signature", x.signature), ("html", sentPerpHtml x)]

def coinWallet (form : List (String × String)) : IO Out := do
  match ← attempt (coinWalletJson form) with
  | .error e => return jsonError e
  | .ok html => return jsonOut [("html", html)]

def coinPrepare (form : List (String × String)) : IO Out := do
  match ← attempt (prepareCoin form) with
  | .error e => return jsonError e
  | .ok p => return jsonOut [("approved", p.approved), ("id", p.id), ("transaction", p.transaction), ("html", preparedCoinHtml p)]

def coinExecute (form : List (String × String)) : IO Out := do
  match ← attempt (executeCoin ((lookup form "id").getD "") ((lookup form "signed").getD "")) with
  | .error e => return jsonError e
  | .ok x => return jsonOut [("status", x.sent.status), ("signature", x.sent.signature), ("html", sentCoinHtml x)]

def saveRules (form : List (String × String)) : Out :=
  let on k := lookup form k == some "1"
  let minimum := ((lookup form "minLiquidity").bind String.toNat?).getD 10000
  let rules : Rules := { blockMint := on "blockMint", blockFreeze := on "blockFreeze", blockUnassessed := on "blockUnassessed", minLiquidity := min minimum 1000000000000 }
  let back := (lookup form "back").getD "/"
  let back := if back.startsWith "/" && !back.startsWith "//" && back.all (fun c => c != '\r' && c != '\n') then back else "/"
  .redirect back s!"{rulesCookie}={rules.encode}; Path=/; Max-Age=31536000; SameSite=Lax"

def apiOut (r : Except String Json) (failure : Nat := 502) : Out := match r with
  | .ok j => .api 200 j.compress
  | .error e => .api failure (Json.mkObj [("error", e)]).compress

/-- The public API under /v1: read-only, no key. -/
def apiRoute (segments : List String) (q : List (String × String)) : IO Out := do
  match segments with
  | [] => return apiOut (.ok (apiIndex ((← auditState.get).bind (·.toOption))))
  | ["token", mint] =>
    unless validMint mint do return apiOut (.error "Not a valid Solana mint address") 400
    let rules := apiRules q
    return apiOut ((← attempt (decision rules mint)).map (decisionJson rules)) 400
  | ["feed"] =>
    return apiOut ((← attempt feed).map fun (pairs, age) => Json.mkObj [("ageMs", age), ("tokens", Json.arr (pairs.map pairJson))])
  | ["launchpads"] =>
    let rules := apiRules q
    return apiOut (← attempt do
      let (pairs, _) ← feed
      let rows ← curveRows rules pairs
      let row (r : CurveRow) : Json := Json.mkObj [("token", pairJson r.pair), ("curve", curveJson r.curve r.verdict), ("authorityPass", match r.gate with | some g => toJson g | none => Json.null), ("pass", r.pass)]
      pure (Json.mkObj [("rules", rulesJson rules), ("curves", Json.arr (rows.map row))]))
  | ["launch"] => return apiOut ((← attempt (launchCheck (apiLaunchInput q))).map launchJson) 400
  | ["coins"] =>
    return apiOut (← attempt do
      let (slot, coins) ← namedCoins
      pure (Json.mkObj [("cluster", (← launchDeployment).net), ("program", (← launchDeployment).program), ("slot", slot),
        ("coins", Json.arr (coins.toArray.map fun (c, n) => coinJson c n))]))
  | ["coin", curve] =>
    unless validMint curve do return apiOut (.error "Not a valid Solana address") 400
    return apiOut (← attempt do
      let c ← readCoin (← launchDeployment) curve
      pure (coinJson c (← coinNameOr curve))) 404
  | ["proofs"] => return apiOut ((stillChecking (← auditState.get) "auditing the proofs").map publicAudit)
  | ["onchain"] => return apiOut ((← onchainReport).elim (.error "This build has no on-chain report") .ok) 404
  | _ => return apiOut (.error "No such endpoint. GET /v1 lists them") 404

def route (method : Method) (target : String) (body cookie : String) : IO Out := do
  let (path, query) := match target.splitOn "?" with
    | p :: rest => (p, "?".intercalate rest)
    | [] => ("/", "")
  let q := parseQuery query
  let rules := cookieRules cookie
  let segments := (path.splitOn "/").filter (!·.isEmpty)
  match method, segments with
  | .get, [] => home rules q target
  | .get, ["token", mint] => if validMint mint then tokenRoute rules mint q target else return .page 404 (layout (← ctxOf rules "/" true) "Not found · LeanPad" (tokenPage (← ctxOf rules "/" true) (esc mint) (.error "Enter a valid Solana mint address") {} none))
  | .get, ["launch"] => launchPage rules q target
  | .get, ["coins"] => coinsPage rules target
  | .get, ["coin", key] => if validMint key then coinPage rules key target else return .text 404 "Not found"
  | .post, ["api", "coin", "wallet"] => coinWallet (parseQuery body)
  | .post, ["api", "coin", "prepare"] => coinPrepare (parseQuery body)
  | .post, ["api", "coin", "execute"] => coinExecute (parseQuery body)
  | .get, ["perps"] => if perpsShown then perpsPage rules q target else return .text 404 "Not found"
  | .post, ["rules"] => return saveRules (parseQuery body)
  | .post, ["api", "trade", "prepare"] => prepare rules (parseQuery body)
  | .post, ["api", "trade", "execute"] => execute (parseQuery body)
  | .post, ["api", "perp", "wallet"] => if perpsShown then perpWallet (parseQuery body) else return .text 404 "Not found"
  | .post, ["api", "perp", "prepare"] => if perpsShown then perpPrepare (parseQuery body) else return .text 404 "Not found"
  | .post, ["api", "perp", "execute"] => if perpsShown then perpExecute (parseQuery body) else return .text 404 "Not found"
  | .get, "v1" :: rest => apiRoute rest q
  | .get, ["api", "health"] => return jsonOut [("ok", true), ("network", "solana-mainnet"), ("server", "Lean 4"), ("rpc", hostOf (← solanaRpc))]
  | .get, ["static", "styles.css"] => return .file "text/css; charset=utf-8" Style.css.toUTF8
  | .get, "static" :: rest => serveStatic ("/".intercalate rest)
  | .get, "source" :: rest =>
    let p := "/".intercalate rest
    if sourceFiles.any (·.1 == p) then return .text 200 (← readSource p) else return .text 404 "Not found"
  | _, _ => return .text 404 "Not found"

def handle (req : Request Body.Stream) : ContextAsync (Response Body.Any) := do
  let target := toString req.line.uri
  let body : String ← req.body.readAll (maximumSize := some 20000)
  let cookie := ((req.line.headers.get? (Header.Name.ofString! "cookie")).map toString).getD ""
  let out ← (do
    try route req.line.method target body cookie
    catch e => pure (Out.page 502 s!"<!doctype html><title>LeanPad</title><p>{esc (toString e)}</p>") : IO Out)
  respond out

def main : IO Unit := do
  let port := ((← IO.getEnv "PORT").bind String.toNat?).getD 4173
  -- Warm what every home page shows: the proof audit and the sample launch's certificate.
  let _ ← IO.asTask (do
    auditState.set (some (← attempt proofAudit))
    sampleLaunch.set (some (← attempt (launchCheck {})))
    if perpsShown then let _ ← attempt (perpCheck {}))
  -- Keep the feed fresh in the background, so a visitor rarely waits on DEX Screener, and a refusal
  -- there leaves the last good feed in place.
  let _ ← IO.asTask (do
    repeat
      let _ ← attempt feed
      IO.sleep 60000)
  -- BOUND_HOST=0.0.0.0 listens on every interface, as a container needs; the default is this machine only.
  let host := ((← IO.getEnv "BOUND_HOST").getD "127.0.0.1").splitOn "." |>.map (·.toNat?.getD 0 |>.toUInt8)
  let part (i : Nat) : UInt8 := host.getD i 0
  let addr : Std.Net.SocketAddress := .v4 ⟨Std.Net.IPv4Addr.ofParts (part 0) (part 1) (part 2) (part 3), port.toUInt16⟩
  let server ← (Std.Http.Server.serve addr (Std.Http.Server.Handler.ofFn handle)).block
  IO.println s!"LeanPad listening on http://{".".intercalate (host.map toString)}:{port}"
  (← IO.getStdout).flush
  server.waitShutdown.block
