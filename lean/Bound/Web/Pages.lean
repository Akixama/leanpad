import Bound.Web.Desk

/-!
# Pages

Every page is a string Lean builds. Text from outside (names, symbols, errors, image addresses)
passes through `esc`, which `Bound.Html.esc_safe` proves cannot open a tag or end an attribute.
Attributes are quoted with `'`, which `esc` escapes too. Nothing here runs in the browser: the
only script LeanPad ships is the wallet connection.
-/

namespace Bound.Web
open Lean Bound.Html

/-! ## Pieces -/

def icon (paths : String) (size : Nat := 16) : String :=
  s!"<svg width='{size}' height='{size}' viewBox='0 0 24 24' fill='none' stroke='currentColor' stroke-width='1.75' stroke-linecap='round' stroke-linejoin='round' aria-hidden='true'>{paths}</svg>"

def iArrow : String := icon "<path d='M5 12h14M13 6l6 6-6 6'/>"
def iArrowUp (size : Nat := 16) : String := icon "<path d='M7 17 17 7M8 7h9v9'/>" size
def iCheck : String := icon "<path d='m5 12 5 5 9-10'/>" 14
def iX (size : Nat := 14) : String := icon "<path d='M6 6l12 12M18 6 6 18'/>" size
def iMinus : String := icon "<path d='M6 12h12'/>" 14
def iSearch : String := icon "<circle cx='11' cy='11' r='7'/><path d='m20 20-4-4'/>"
def iExternal : String := icon "<path d='M14 4h6v6M20 4l-9 9M18 14v5a1 1 0 0 1-1 1H5a1 1 0 0 1-1-1V7a1 1 0 0 1 1-1h5'/>" 14
def iHelp : String := icon "<circle cx='12' cy='12' r='9'/><path d='M9.5 9.5a2.5 2.5 0 1 1 3.5 2.3c-.6.3-1 .8-1 1.5v.7M12 17h.01'/>"
def iMenu : String := icon "<path d='M4 7h16M4 12h16M4 17h16'/>" 18
def iRefresh : String := icon "<path d='M20 12a8 8 0 1 1-2.3-5.7M20 4v5h-5'/>" 14

def brand : String :=
  "<a class='brand' href='/' aria-label='LeanPad home'><svg width='20' height='20' viewBox='80 76 248 248' aria-hidden='true'><path d='M112 100V300H296M184 228C244 216 280 172 290 104' fill='none' stroke='currentColor' stroke-width='42' stroke-linecap='round' stroke-linejoin='round'/></svg><span>LeanPad</span></a>"

def cls (ok : Bool) : String := if ok then "pass" else "fail"

/-- A token's picture, over its first letter for when the picture does not load. -/
def avatar (symbol image : String) (size : Nat := 32) : String :=
  let letter := esc ((symbol.take 1).toString.toUpper)
  let img := if image.startsWith "https://" then s!"<img src='{esc image}' alt='' loading='lazy'>" else ""
  s!"<span class='token-avatar' style='width:{size}px;height:{size}px'><span>{if letter.isEmpty then "?" else letter}</span>{img}</span>"

def liquidityText (p : Pair) : String :=
  if p.onCurve then "On curve" else if !p.liquidityReported then "Not reported" else usd p.liquidityUsd

def changeCls (x : Float) : String := if x >= 0 then "up" else "down"

/-- Raw token units with `decimals` places, shown with at most six. -/
def tokenAmount (raw decimals : Nat) : String := decimal raw decimals 6

def sectionHead (title copy : String) (action : String := "") : String :=
  s!"<div class='section-head'><div><h2>{title}</h2>{if copy.isEmpty then "" else s!"<p>{copy}</p>"}</div>{if action.isEmpty then "" else s!"<div class='section-head-action'>{action}</div>"}</div>"

/-- Lean source, one line per row, with comments, theorems and definitions marked. -/
def codeLines (text : String) (label : String) (extra : String := "") : String :=
  let lines := (text.trimAsciiEnd.toString.splitOn "\n").toArray
  let rows := lines.mapIdx fun i line =>
    let t := line.trimAscii.toString
    let kind := if t.startsWith "/-" || t.startsWith "--" then "code-comment"
      else if t.startsWith "theorem" then "code-theorem"
      else if t.startsWith "def " || t.startsWith "structure" || t.startsWith "#" || t.startsWith "inductive" then "code-def" else ""
    s!"<div class='code-line'><span class='code-number'>{i + 1}</span><span class='{kind}'>{if line.isEmpty then " " else esc line}</span></div>"
  s!"<div class='code-scroll {extra}' role='region' aria-label='{esc label}' tabindex='0'>{String.join rows.toList}</div>"

/-! ## The frame -/

/-- The perps are hidden unless the server starts with `BOUND_PERPS=1`: no link, no page, no proofs or source shown. -/
initialize perpsShown : Bool ← return (← IO.getEnv "BOUND_PERPS") == some "1"

def perpsLink : String := if perpsShown then "<a href='/perps'>Perps</a>" else ""

structure Ctx where
  rules : Rules
  live : Bool
  now : Nat
  /-- The page's own path and query, where saving the rules returns to. -/
  path : String

def navLinks : String :=
  "<a href='/#live'>Feed</a><a href='/#launchpads'>Launchpads</a><a href='/#launch'>Launch</a><a href='/coins'>Coins</a>" ++ perpsLink ++ "<a href='/#proofs'>Proofs</a><a href='/#api'>API</a><a href='/#source'>Lean source</a><a href='/#limits'>Limits</a>"

def header (c : Ctx) : String :=
  let status := if c.live then "<span class='net-status live'><span class='net-dot'></span>Mainnet · live</span>"
    else "<span class='net-status fail'><span class='net-dot'></span>Mainnet · feed error</span>"
  s!"<header class='site-header'><div class='header-inner'>{brand}<nav class='site-nav' aria-label='Main navigation'>{navLinks}</nav><div class='header-right'>{status}<a class='button-secondary small' href='#rules'>Your rules</a><a class='icon-button about-button' href='#about' aria-label='About LeanPad'>{iHelp}</a><details class='menu'><summary class='icon-button' aria-label='Menu'>{iMenu}</summary><nav class='menu-nav' aria-label='Menu'>{navLinks}</nav></details></div></div></header>"

def switchRow (name title copy : String) (on : Bool) : String :=
  s!"<label class='rule-option'><span><strong>{title}</strong><small>{copy}</small></span><input type='checkbox' class='switch' name='{name}' value='1'{if on then " checked" else ""}></label>"

def modal (id label body : String) : String :=
  s!"<div class='modal-target' id='{id}'><a class='backdrop' href='#close' aria-label='Close'></a><div class='modal-wrap'><div class='modal' role='dialog' aria-modal='true' aria-label='{label}'><div class='modal-top'><h2>{label}</h2><a class='icon-button' href='#close' aria-label='Close'>{iX 18}</a></div>{body}</div></div></div>"

def rulesModal (c : Ctx) : String :=
  let r := c.rules
  modal "rules" "Your rules" <|
    "<p class='modal-copy'>Lean must satisfy every rule you turn on. They are kept in a cookie in this browser.</p>" ++
    s!"<form method='post' action='/rules'><input type='hidden' name='back' value='{esc c.path}'>" ++
    switchRow "blockMint" "Mint authority revoked" "Block a token if more supply can be minted" r.blockMint ++
    switchRow "blockFreeze" "Freeze authority revoked" "Block a token if an authority can freeze accounts" r.blockFreeze ++
    switchRow "blockUnassessed" "Extensions assessed" "Block Token-2022 mints with undecoded extensions" r.blockUnassessed ++
    s!"<label class='rule-option'><span><strong>Minimum liquidity</strong><small>Curve SOL valued in Lean, or reported pool liquidity</small></span><span class='usd-input'><span>$</span><input type='number' name='minLiquidity' min='0' max='1000000000000' step='100' value='{r.minLiquidity}'></span></label>" ++
    "<button class='button-primary wide' type='submit'>Save rules</button></form>"

def aboutModal : String :=
  modal "about" "About LeanPad" <|
    "<p class='modal-copy'>LeanPad is a Solana desk written in Lean 4, server and pages included. It reads mint accounts, launchpad curves and swap transactions from mainnet and checks them against your rules in Lean before a wallet signs. Its launchpad states every rule of a coin as a theorem, and its on-chain program is written in Lean too.</p>" ++
    s!"<a class='text-link' href='/#source'>Read the Lean source {iArrow}</a>"

def footer : String :=
  s!"<footer class='site-footer'><div class='footer-brand'>{brand}<p>Live Solana discovery with rules you can read</p></div>" ++
  "<div><h3>Explore</h3><a href='/#live'>Feed</a><a href='/#launchpads'>Launchpads</a><a href='/#launch'>Launch</a><a href='/coins'>Coins</a>" ++ perpsLink ++ "<a href='/#proofs'>Proofs</a><a href='/#api'>API</a><a href='/#source'>Lean source</a><a href='/#limits'>Limits</a></div>" ++
  s!"<div><h3>Sources</h3><a href='https://solana.com/docs' target='_blank' rel='noopener'>Solana docs {iArrowUp 14}</a><a href='https://dexscreener.com/solana' target='_blank' rel='noopener'>DEX Screener {iArrowUp 14}</a><a href='https://github.com/aeyakovenko/lean-svm' target='_blank' rel='noopener'>lean-svm {iArrowUp 14}</a></div>" ++
  "<p class='footer-bottom'>LeanPad runs on Solana mainnet. Nothing here is financial advice.</p></footer>"

def layout (c : Ctx) (title main : String) (script : Bool := false) : String :=
  "<!doctype html><html lang='en'><head><meta charset='utf-8'><meta name='viewport' content='width=device-width, initial-scale=1'><meta name='theme-color' content='#0b0d13'>" ++
  "<meta name='description' content='Live Solana tokens and launchpad curves checked in Lean 4 before your wallet signs.'>" ++
  s!"<title>{esc title}</title><link rel='icon' href='/static/favicon.svg' type='image/svg+xml'><link rel='stylesheet' href='/static/styles.css'></head><body>" ++
  header c ++ "<main>" ++ main ++ "</main>" ++ footer ++ rulesModal c ++ aboutModal ++
  (if script then "<script src='/static/wallet.js' defer></script>" else "") ++ "</body></html>"

/-! ## The goal view: one token, the facts above the line and the goal below it -/

instance : Inhabited Pricing := ⟨.unknown⟩
deriving instance Inhabited for Bound.CurveReading

def hyp (label expr fact : String) (required allowed : Bool) : String :=
  let state := if !required then "skip" else cls allowed
  let mark := if !required then iMinus else if allowed then iCheck else iX
  let aria := if !required then "Not required" else if allowed then "Allowed" else "Blocked"
  s!"<div class='hyp {state}'><span class='hyp-label'><strong>{label}</strong><code>{esc expr}</code></span><span class='hyp-fact'>{fact}</span><span class='hyp-mark' aria-label='{aria}'>{mark}</span></div>"

def curveState (r : CurveReading) : String :=
  if r.graduated then "Graduated" else if !r.quoteIsSol then "Not SOL" else if r.pricing == .unknown then "Unpriced" else "Trading"

def marketLine (rules : Rules) (d : Decision) : String :=
  let f := d.facts
  let (msg, note, value) := match d.verdict, f.curve with
    | some v, some c =>
      let r := c.reading.getD default
      let msg := if d.marketPass then "Curve liquidity meets your minimum"
        else if r.graduated then "The curve has graduated and no longer trades here"
        else if !r.quoteIsSol then "The curve trades against another token, not SOL"
        else if r.tokensLeft == 0 then "Nothing is left on the curve"
        else if !v.priced then "Lean cannot price this curve, so it refuses buys"
        else "Curve liquidity is below your minimum"
      (msg, s!"Real SOL on the {c.pad.name} curve, valued in Lean at the live SOL price", usdNat v.liquidityUsd)
    | _, some c => ("Lean could not read this launchpad curve, so it fails closed",
        s!"{c.pad.name} curve account {shortKey c.key}", "No reading")
    | _, none => match f.pair with
      | some p =>
        let msg := if d.marketPass then "Reported liquidity meets your minimum"
          else if p.onCurve then s!"On a {esc p.dex} curve Lean does not read yet, so it fails closed"
          else "Reported liquidity is below your minimum"
        (msg, "Market data from DEX Screener", liquidityText p)
      | none => ("No market pair found for this mint", "Market data from DEX Screener", "No pair")
  s!"<div class='goal-market {cls d.marketPass}'><span>{msg}<small>{note}</small></span><strong>{value} <span class='goal-min'>≥ {usdNat rules.minLiquidity}</span></strong><a href='#rules'>Edit rules</a></div>"

def curvePanel (c : CurveRead) (v : Option LaunchpadVerdict) : String :=
  match c.reading with
  | none => ""
  | some r =>
    let pct := s!"{r.progressBps / 100}.{(r.progressBps % 100) / 10}%"
    s!"<div class='goal-curve'><span class='goal-caption'><span>r : CurveReading</span><span>{c.pad.name}, read from its account</span></span>" ++
    s!"<div class='curve-bar' aria-label='Curve {pct} complete'><i style='width:{r.progressBps / 100}%'></i></div><dl>" ++
    s!"<div><dt>Progress</dt><dd>{pct}</dd></div><div><dt>Raised</dt><dd>{sol r.raised} SOL</dd></div>" ++
    s!"<div><dt>Curve liquidity</dt><dd>{(v.map fun v => usdNat v.liquidityUsd).getD "—"}</dd></div><div><dt>State</dt><dd>{curveState r}</dd></div></dl>" ++
    s!"<p class='curve-pricing'>{r.pricing.describe}</p></div>"

def goalView (rules : Rules) (d : Decision) : String :=
  let f := d.facts
  let m := f.decoded.facts
  let ext := if m.extensionsAssessed then (if f.decoded.extensionTypes.isEmpty then "None" else s!"{f.decoded.extensionTypes.length} assessed") else "Unassessed"
  s!"<div class='goal-body'><div class='goal-caption'><span>f : MintFacts</span><span>slot {commas f.slot}</span></div>" ++
  hyp "Mint authority" "mintAllowed p f" (if m.mintAuthorityActive then "Active" else "Revoked") rules.blockMint d.mintOk ++
  hyp "Freeze authority" "freezeAllowed p f" (if m.freezeAuthorityActive then "Active" else "Revoked") rules.blockFreeze d.freezeOk ++
  hyp "Token extensions" "extensionsAllowed p f" ext rules.blockUnassessed d.extensionsOk ++
  s!"<div class='goal-target {cls d.gate}'><code><span class='turnstile'>⊢</span> authorityGate p f = true</code><strong>{if d.gate then "Holds" else "Fails"}</strong></div>" ++
  marketLine rules d ++ ((f.curve.map fun c => curvePanel c d.verdict).getD "") ++ "</div>"

def goalWait (msg : String) (error : Bool := false) : String :=
  s!"<div class='goal-body goal-wait{if error then " error" else ""}'>{esc msg}</div>"

def verdictTitle (d : Decision) : String := if d.pass then "Your rules pass" else "Your rules block this mint"

/-! ## Home: the desk -/

def matchesQuery (q : String) (p : Pair) : Bool :=
  let q := q.trimAscii.toString.toLower
  q.isEmpty || ((p.name ++ " " ++ p.symbol ++ " " ++ p.mint ++ " " ++ p.dex).toLower.splitOn q).length > 1

def desk (c : Ctx) (pairs : Array Pair) (feedError : Option String) (q selected : String)
    (decision : Except String Decision) : String :=
  let latest := pairs.qsort (fun a b => a.createdAt > b.createdAt)
  let visible := (latest.filter (matchesQuery q)).extract 0 7
  let qs := if q.isEmpty then "" else s!"&q={urlEncode q}"
  let rows := visible.map fun p =>
    s!"<a class='desk-row{if p.mint == selected then " selected" else ""}' href='/?mint={p.mint}{qs}#top'>{avatar p.symbol p.image}<span class='desk-token'><strong>{esc p.symbol}</strong><small>{esc p.name}</small></span><span class='desk-venue'>{esc p.dex}<small>{ago c.now p.createdAt} ago</small></span><span class='desk-liq{if p.liquidityReported then "" else " quiet"}'>{liquidityText p}</span></a>"
  let empty := match feedError with
    | some _ => "The live feed is unavailable. Paste a mint address to evaluate it directly"
    | none => "No matching profile. Paste a mint address to evaluate it directly"
  let pair := match decision with | .ok d => d.facts.pair | .error _ => none
  let shown := (pairs.find? (·.mint == selected)).orElse fun _ => pair
  let head := if selected.isEmpty then "<div class='goal-title'><strong>Goal view</strong><span>No token selected</span></div>"
    else match shown with
      | some p => s!"{avatar p.symbol p.image 36}<div class='goal-title'><strong>{esc p.symbol}</strong><span>{esc p.name} · {shortKey selected}</span></div>"
      | none => s!"{avatar "?" "" 36}<div class='goal-title'><strong>Mint</strong><span>{shortKey selected}</span></div>"
  let body := match decision with
    | .ok d => goalView c.rules d ++ s!"<div class='goal-actions'><a class='button-primary' href='/token/{selected}'>{if d.pass then "Inspect and trade" else "Full inspection"} {iArrow}</a><a class='button-quiet' href='https://explorer.solana.com/address/{selected}' target='_blank' rel='noopener'>Explorer {iExternal}</a></div>"
    | .error e => if selected.isEmpty then goalWait "Choose a token to evaluate it against your rules" else goalWait e true
  "<section class='desk' id='top'><div class='desk-heading'><h1>Lean checks the mint before your wallet signs</h1><p>Pick a recent Solana token or paste any mint. LeanPad reads its authorities at a confirmed slot, reads its launchpad curve if it has one, and runs your rules in Lean.</p></div><div class='desk-grid'>" ++
  s!"<div class='panel desk-feed'><form class='desk-search' method='get' action='/'>{iSearch}<input name='q' value='{esc q}' placeholder='Token, venue or mint address' aria-label='Search tokens or paste a mint'><button type='submit'>Evaluate</button></form>" ++
  "<div class='desk-cols'><span>Token</span><span>Venue</span><span>Liquidity</span></div><div class='desk-rows'>" ++
  (if visible.isEmpty then s!"<div class='desk-empty'>{empty}</div>" else String.join rows.toList) ++
  s!"</div><a class='desk-foot' href='#live'>All {pairs.size} recent tokens {iArrow}</a></div>" ++
  s!"<div class='panel goal'><div class='goal-head'>{head}<span class='goal-engine'>Lean 4</span></div>{body}</div></div>" ++
  "<ul class='desk-facts'><li>Mint facts from a confirmed Solana account</li><li>Launchpad curves read in Lean</li><li>Your wallet signs only the approved transaction</li></ul></section>"

def feedSection (c : Ctx) (pairs : Array Pair) (age : Nat) (error : Option String) (find sort : String) (all : Bool) : String :=
  let filtered := pairs.filter (matchesQuery find)
  let sorted := match sort with
    | "volume" => filtered.qsort (fun a b => a.volume24hUsd > b.volume24hUsd)
    | "liquidity" => filtered.qsort (fun a b => a.liquidityUsd > b.liquidityUsd)
    | _ => filtered.qsort (fun a b => a.createdAt > b.createdAt)
  let visible := if all then sorted else sorted.extract 0 10
  let row (p : Pair) :=
    s!"<a class='token-row' href='/token/{p.mint}'><span class='row-token'>{avatar p.symbol p.image}<span><strong>{esc p.symbol}</strong><small>{esc p.name}</small></span></span><span class='row-venue'>{esc p.dex}</span><span class='row-age'>{ago c.now p.createdAt}</span><span class='row-num{if p.liquidityReported then "" else " quiet"}'>{liquidityText p}</span><span class='row-num'>{usd p.volume24hUsd}</span><span class='row-num {changeCls p.change1h}'>{pct p.change1h}</span><span class='row-arrow'>{iArrowUp}</span></a>"
  let opt (v l : String) := s!"<option value='{v}'{if sort == v then " selected" else ""}>{l}</option>"
  let table := match error with
    | some e => s!"<div class='table-state error'>Live feed unavailable: {esc e}</div>"
    | none => if visible.isEmpty then "<div class='table-state'>No tokens match. Paste a valid mint to inspect it directly</div>" else String.join (visible.map row).toList
  let base := s!"/?find={urlEncode find}&sort={urlEncode sort}"
  let more := if filtered.size > 10 then (if all then s!"<a href='{base}#live'>Show fewer</a>" else s!"<a href='{base}&all=1#live'>Show all {filtered.size}</a>") else ""
  "<section class='content-section' id='live'>" ++
  sectionHead "Recent tokens" "The latest Solana profiles and boosts on DEX Screener, with live market figures. Choose one to read its mint and run your rules" s!"<span class='meta'>{if error.isSome then "Feed unavailable" else s!"Updated {age / 1000}s ago"}</span>" ++
  s!"<div class='panel market'><form class='market-toolbar' method='get' action='/#live'><label class='field market-search'>{iSearch}<input name='find' value='{esc find}' placeholder='Search or paste a mint' aria-label='Search tokens'></label><label class='field market-sort'>Sort<select name='sort'>{opt "recent" "Newest"}{opt "volume" "24h volume"}{opt "liquidity" "Liquidity"}</select></label><button class='button-secondary' type='submit'>{iRefresh} Apply</button></form>" ++
  "<div class='table-head'><span>Token</span><span>Venue</span><span>Age</span><span>Liquidity</span><span>24h volume</span><span>1h</span><span></span></div>" ++
  s!"<div class='token-table'>{table}</div><div class='market-foot'><span>{filtered.size} tokens · DEX Screener</span>{more}</div></div>" ++
  "<p class='footnote'>A recent sample, not every new launch. Tokens marked on curve still trade on a launchpad bonding curve and have no pool yet.</p></section>"

/-! ## The aggregator -/

def padCopy : Launchpad → String
  | .pumpFun => "Constant product, read from the curve account at the mint's PDA. Lean prices a buy exactly"
  | .launchLab => "Constant product priced exactly, fixed price by its spot; linear curves are refused"
  | .meteoraDbc => "Bounded by the pool's spot price, which a buy only raises. Lean refuses quotes above it"

def launchpadsSection (rows : Except String (Array CurveRow)) : String :=
  let head := sectionHead "Every launchpad, one set of rules"
    "Lean reads each launchpad's curve account itself, values the SOL on it, bounds what a buy can return and applies your rules the same way on all of them. A curve Lean cannot price is refused"
  match rows with
  | .error e => "<section class='content-section' id='launchpads'>" ++ head ++ s!"<div class='panel table-state error'>Curves unavailable: {esc e}</div></section>"
  | .ok rows =>
    let card (pad : Launchpad) :=
      let mine := rows.filter (·.curve.pad == pad)
      let read := mine.filter (·.curve.reading.isSome)
      s!"<div class='pad-card'><div class='pad-name'><strong>{pad.name}</strong><code>{shortKey pad.program}</code></div><dl><div><dt>Curves in the feed</dt><dd>{mine.size}</dd></div><div><dt>Read by Lean</dt><dd>{read.size}</dd></div><div><dt>Pass your rules</dt><dd>{(mine.filter (·.pass)).size}</dd></div></dl><p>{padCopy pad}</p></div>"
    let row (r : CurveRow) :=
      let p := r.pair
      match r.curve.reading, r.verdict with
      | some c, some v =>
        let why := if r.pass then "Pass" else if r.gate == some false then "Authority" else if !v.tradable then curveState c
          else if !v.priced then "Unpriced" else if !v.liquidityPass then "Liquidity" else "Blocked"
        s!"<a class='pad-row' href='/token/{p.mint}'><span class='row-token'>{avatar p.symbol p.image}<span><strong>{esc p.symbol}</strong><small>{esc p.name}</small></span></span><span class='pad-venue'>{r.curve.pad.name}</span><span class='pad-progress'><span class='curve-bar'><i style='width:{c.progressBps / 100}%'></i></span><small>{c.progressBps / 100}%</small></span><span class='row-num'>{sol c.raised} SOL</span><span class='row-num'>{usdNat v.liquidityUsd}</span><span class='pad-pricing'>{c.pricing.describe}</span><span class='pad-verdict {cls r.pass}'>{why}</span></a>"
      | _, _ =>
        s!"<a class='pad-row' href='/token/{p.mint}'><span class='row-token'>{avatar p.symbol p.image}<span><strong>{esc p.symbol}</strong><small>{esc p.name}</small></span></span><span class='pad-venue'>{r.curve.pad.name}</span><span class='pad-progress quiet'>—</span><span class='row-num quiet'>—</span><span class='row-num quiet'>—</span><span class='pad-pricing'>Account not read</span><span class='pad-verdict fail'>Refused</span></a>"
    let sorted := rows.qsort fun a b => (a.curve.reading.map (·.progressBps)).getD 0 > (b.curve.reading.map (·.progressBps)).getD 0
    "<section class='content-section' id='launchpads'>" ++ head ++
    s!"<div class='pad-cards'>{String.join (Launchpad.all.map card)}</div>" ++
    "<div class='panel pad-table'><div class='pad-head'><span>Token</span><span>Launchpad</span><span>Progress</span><span>Raised</span><span>Curve liquidity</span><span>Pricing</span><span>Your rules</span></div>" ++
    (if rows.isEmpty then "<div class='table-state'>No token in the current sample is on a curve Lean reads</div>" else String.join (sorted.map row).toList) ++
    "</div><p class='footnote'>Curves come from the same recent sample, so how many sit on each launchpad changes minute to minute. Paste any launchpad mint in the search above and Lean reads its curve directly. A curve account counts only if the launchpad's program owns it and it trades the mint it was found under.</p></section>"

/-! ## Launch -/

def conditions : List (String × String) :=
  [("Decimals", "l.decimals ≤ 9"), ("Virtual SOL", "0 < l.virtualSol"), ("Supply", "0 < l.curveSupply"),
   ("Supply below virtual tokens", "l.curveSupply < l.virtualTokens"), ("Fits a u64", "l.virtualTokens ≤ u64Max"),
   ("Fee at most 1%", "l.feeBps ≤ maxFeeBps"), ("Graduation target", "0 < l.graduationSol"),
   ("Reserve fits a u64", "l.virtualSol + l.graduationSol ≤ u64Max"),
   ("Graduation is reachable", "target × (vTok − supply) ≤ vSol × supply"),
   ("Reserve covers the pool", "l.virtualTokens ≤ supply + poolReserve"),
   ("Total supply fits a u64", "supply + poolReserve ≤ u64Max"),
   ("The pool can always open", "vSol ≤ target × (vTok − supply − 1)")]

def andList : List String → String
  | [] => ""
  | [a] => a
  | xs => ", ".intercalate xs.dropLast ++ " and " ++ xs.getLast!

def perMillion (n : Nat) : String := decimal n 3 3

def onchainNote (report : Option Json) (mainnet : Bool := false) : String :=
  let body := match report with
    | none => s!"<p>BoundLaunch, the on-chain program, is written in Lean in <code>onchain/BoundLaunch.lean</code>. Build and test it locally to see its report here. It runs on {if mainnet then "mainnet" else "devnet and is not deployed to mainnet yet"}.</p>"
    | some r =>
      let n (k : String) : Nat := (natOf (r.getObjValD k)).getD 0
      let replay := str r "leanReplay"
      s!"<p>BoundLaunch is written in Lean and compiled to a {commas (n "soBytes")} byte Solana program by lean-svm. In LiteSVM, against the real SPL Token program, it refused {n "refusedLaunches"} launches that break a rule, then ran {n "buys"} buys, {n "sells"} sells and {n "claims"} fee claims in random order. The curve graduated and refused every trade until a stranger migrated it: {sol (n "poolSol")} SOL and {millions (n "poolTokens")} M tokens went into the pool, {millions (n "burned")} M were burned, and {n "poolSteps"} more random steps traded in the pool. A second migration was refused.</p>" ++
      (if replay.isEmpty then "" else s!"<p class='onchain-replay'><span class='turnstile'>⊢</span> {esc (replay.replace "Bound.Launch.step" "")}<code>Bound.Launch.step</code></p>") ++
      s!"<dl class='onchain-stats'><div><dt>Launch</dt><dd>{commas (n "cuLaunch")} CU</dd></div><div><dt>Buy</dt><dd>≤ {commas (n "cuBuyMax")} CU</dd></div><div><dt>Sell</dt><dd>≤ {commas (n "cuSellMax")} CU</dd></div>" ++
      (if n "cuMigrate" > 0 then s!"<div><dt>Migrate</dt><dd>{commas (n "cuMigrate")} CU</dd></div>" else "") ++
      (if mainnet then "<div><dt>Mainnet</dt><dd><a class='text-link' href='/coins'>Live</a></dd></div><div><dt>Outside review</dt><dd>Not yet</dd></div></dl>"
       else "<div><dt>Devnet</dt><dd><a class='text-link' href='/coins'>Live</a></dd></div><div><dt>Mainnet</dt><dd>Not deployed</dd></div></dl>")
  s!"<div class='onchain-note'><h3>The program behind it</h3>{body}</div>"

def promiseList (audit : Option Json) (key : String := "promises") : String :=
  match audit with
  | none => "<p class='proof-boundary'>Lean is still auditing the proofs.</p>"
  | some a => String.join ((arr (a.getObjValD key)).toList.map fun p =>
      let doc := str p "doc"
      let (area, rest) := match doc.splitOn " · " with
        | a :: r => (a, " · ".intercalate r)
        | [] => ("", "")
      s!"<div class='proof-item'><code>{esc (str p "name")}</code><p><span class='promise-area'>{esc area}</span> {esc rest}</p></div>")

def launchSection (input : LaunchInput) (result : Except String LaunchResult) (audit : Option Json) (report : Option Json) (mainnet : Bool := false) : String :=
  let field (lbl name value unit : String) :=
    s!"<label>{lbl}<span class='unit-input'><input name='{name}' inputmode='decimal' value='{esc value}'><span>{unit}</span></span></label>"
  let form :=
    "<form class='panel launch-form' method='get' action='/launch#launch'><div class='launch-pair'>" ++
    s!"<label>Name<input name='name' maxlength='32' value='{esc input.name}'></label><label>Ticker<input name='ticker' maxlength='10' value='{esc input.ticker}'></label></div>" ++
    field "Virtual SOL" "virtualSol" input.virtualSol "SOL" ++ field "Virtual tokens" "virtualTokens" input.virtualTokens "M" ++
    "<div class='launch-pair'>" ++ field "Supply on the curve" "curveSupply" input.curveSupply "M" ++ field "Pool reserve" "poolReserve" input.poolReserve "M" ++ "</div>" ++
    "<div class='launch-pair'>" ++ field "Fee" "feeBps" input.feeBps "bps" ++ field "Graduates at" "graduationSol" input.graduationSol "SOL" ++ "</div>" ++
    field "Test buy size" "buySol" input.buySol "SOL" ++
    "<p class='trade-note'>Six decimals. The curve supply and the pool reserve are minted once and the mint authority is revoked in the same instruction. At the target the curve locks until anyone migrates it into a pool with no withdraw.</p>" ++
    s!"<button class='button-primary wide' type='submit'>Check with Lean {iArrow}</button>" ++
    (match result with | .error e => if e.startsWith "Lean is still" then "" else s!"<p class='trade-error' role='alert'>{esc e}</p>" | .ok _ => "") ++ "</form>"
  let goal := match result with
    | .error e => s!"<div class='panel goal launch-goal'><div class='goal-head'><div class='goal-title'><strong>{if e.startsWith "Lean is still" then "Checking" else "Not checked"}</strong><span>l : Launch</span></div><span class='goal-engine'>Lean 4</span></div><div class='goal-body goal-wait'>{if e.startsWith "Lean is still" then esc e else "Fix the numbers to see the goal"}</div></div>"
    | .ok r =>
      let hyps := (conditions.zip r.checks).map fun (x : (String × String) × Bool) => let ((lbl, expr), ok) := x
        s!"<div class='hyp {cls ok}'><span class='hyp-label'><strong>{lbl}</strong><code>{esc expr}</code></span><span class='hyp-fact'></span><span class='hyp-mark'>{if ok then iCheck else iX}</span></div>"
      s!"<div class='panel goal launch-goal'><div class='goal-head'><div class='goal-title'><strong>{if r.certified then "Certified" else "Not valid"}</strong><span>l : Launch</span></div><span class='goal-engine'>Lean 4.36.0</span></div><div class='goal-body'>{String.join hyps}" ++
      s!"<div class='goal-target {cls r.certified}'><code><span class='turnstile'>⊢</span> Promises launch</code><strong>{if r.certified then "Proven" else "Not proven"}</strong></div>" ++
      (if r.certified then s!"<p class='launch-axioms'>Rests on {andList r.axioms}, Lean's own axioms, and nothing else</p>" else "") ++
      (if !r.valid then "<p class='launch-axioms'>Lean refuses to state a launch that breaks a rule, so no certificate is written</p>"
       else if !r.certified then s!"<p class='launch-axioms'>Lean did not accept the certificate: {esc (r.output.take 300).toString}</p>" else "") ++ "</div></div>"
  let preview := match result with
    | .ok r => if !r.valid then "" else
      s!"<dl class='metric-grid launch-preview'><div><dt>Opening price, per million</dt><dd>{perMillion r.openPrice} SOL</dd></div><div><dt>First {sol r.buy} SOL buy</dt><dd>{millions r.firstOut} M</dd></div><div><dt>Buys to fill, in Lean</dt><dd>{r.buys}</dd></div><div><dt>{if r.final.complete then "Graduates at" else "Stops at"}</dt><dd>{sol r.final.realSol} SOL · {millions r.final.sold} M sold</dd></div>" ++
      (if r.pool.migrated then s!"<div><dt>Pool opens with</dt><dd>{sol r.pool.vSol} SOL</dd></div><div><dt>Against</dt><dd>{millions r.pool.vTok} M tokens</dd></div><div><dt>Burned at migration</dt><dd>{millions r.pool.burned} M</dd></div><div><dt>Pool price, per million</dt><dd>{perMillion r.poolPrice} SOL{if r.poolPrice ≥ r.lastPrice then ", not below the curve" else ""}</dd></div>" else "") ++ "</dl>" ++
      (if r.final.complete then "" else s!"<p class='footnote'>A {sol r.buy} SOL buy would go past the supply before the target, so Lean's run of equal buys stops short. A smaller final buy still graduates the curve.</p>") ++
      s!"<div class='launch-cert'><div class='panel editor'><div class='editor-top'><span class='editor-file'>Certificate.lean</span><span class='meta'>checked by Lean</span></div>{codeLines r.certificate "Launch certificate" "cert-code"}</div><aside class='proof-aside'><h3>What the certificate proves</h3>{promiseList audit}</aside></div>"
    | .error _ => ""
  "<section class='content-section' id='launch'>" ++
  sectionHead "Launch a coin whose rules are theorems" "State the numbers. Lean decides whether they are valid, writes the coin's certificate and proves every promise below for it, before anything is launched" ++
  s!"<div class='launch-layout'>{form}{goal}</div>{preview}{onchainNote report mainnet}</section>"

/-! ## Method, proofs, source, venues, limits -/

def methodSection : String :=
  let steps := [("Read", "LeanPad requests the mint account and, for a token still on a launchpad, its curve account, at a confirmed slot."),
    ("Apply", "Your rules decide which authority and liquidity conditions must hold."),
    ("Evaluate", "Lean decodes the bytes and decides, in the same process that serves this page."),
    ("Explain", "The result shows each check, the Solana slot and the exact source.")]
  "<section class='content-section' id='method'>" ++ sectionHead "From mint to result" "One path from a mint address to a result you can inspect. The proofs state exactly what a pass entails" ++
  "<ol class='method-steps'>" ++ String.join (steps.mapIdx fun i (t, c) => s!"<li><span class='step-n'>{i + 1}</span><h3>{t}</h3><p>{c}</p></li>") ++ "</ol></section>"

def moduleCopy : String → String
  | "Bound.Launch" => "The launchpad: every promise about a coin"
  | "Bound.Perp" => "Perpetual markets: every promise to traders and LPs"
  | "Bound.Launchpads" => "Reading pump.fun, LaunchLab and Meteora DBC curves"
  | "Bound.Crypto" => "SHA-256, base64 and program addresses"
  | "Bound.Html" => "Escaping every page LeanPad serves"
  | "Bound.TxCheck" => "The swap transaction Jupiter builds"
  | "Bound.Tx" => "Reading Solana transaction bytes"
  | "Bound.Curve" => "pump.fun bonding curves"
  | "Bound.Trade" => "Quote limits before signing"
  | "Bound.Gate" => "Mint authority rules"
  | "Bound.Mint" => "SPL mint accounts"
  | "Bound.Bytes" => "Bytes, little-endian numbers, base58"
  | _ => ""

def proofsSection (audit : Except String Json) : String :=
  let head := sectionHead "Every proof, audited" "Lean reads the compiled LeanPad modules and follows every theorem down to the axioms it rests on. Nothing may rest on <code>sorry</code>, on a new axiom or on compiled code giving the answer"
  let body := match audit with
    | .error e => s!"<div class='panel table-state{if e.startsWith "Lean is still" then "" else " error"}'>{esc e}</div>"
    | .ok a =>
      let theorems := (arr (a.getObjValD "theorems")).filter fun t => perpsShown || str t "module" != "Bound.Perp"
      let modules := theorems.foldl (fun acc t => let m := str t "module"; if acc.contains m then acc else acc.push m) #[]
      let groups := (modules.map fun m => (m, theorems.filter (str · "module" == m))).qsort (fun a b => a.2.size > b.2.size)
      let ok := (a.getObjValAs? Bool "ok").toOption.getD false
      let n (k : String) := (natOf (a.getObjValD k)).getD 0
      s!"<dl class='metric-grid audit-stats'><div><dt>Theorems</dt><dd>{theorems.size}</dd></div><div><dt>Declarations read</dt><dd>{n "declarations"}</dd></div><div><dt>Unfinished</dt><dd>{(arr (a.getObjValD "problems")).size}</dd></div><div><dt>Axioms used</dt><dd class='{if ok then "up" else "down"}'>{if ok then "Lean's own only" else "Problems found"}</dd></div></dl>" ++
      "<div class='panel audit-list'>" ++ String.join (groups.toList.mapIdx fun i (m, ts) =>
        let rows := ts.toList.map fun t =>
          let axs := (arr (t.getObjValD "axioms")).toList.filterMap (·.getStr?.toOption)
          s!"<div class='audit-row'><code>{esc (((str t "name").replace "Bound.Launch." "").replace "Bound." "")}</code><span class='audit-axioms'>{if axs.isEmpty then "no axioms" else " · ".intercalate axs}</span></div>"
        s!"<details class='audit-group'{if i == 0 then " open" else ""}><summary class='audit-head'><span><strong>{esc (m.replace "Bound." "")}.lean</strong><small>{moduleCopy m}</small></span><span class='meta'>{ts.size} theorems</span></summary><div class='audit-rows'>{String.join rows}</div></details>") ++
      s!"</div><p class='footnote'>Lean {esc (str a "lean")}. A theorem proves what it states: the launchpad's promises are about the model in Launch.lean. That the on-chain program follows the model is tested, not proven.</p>"
  "<section class='content-section' id='proofs'>" ++ head ++ body ++ "</section>"

/-- The files the source tabs show: what each is, and where it lives in the repository. -/
def allSourceFiles : List (String × String × String) :=
  [("lean/Bound/Launch.lean", "Launch.lean", "The launchpad model: Valid, Promises and the theorem bound"),
   ("lean/Bound/Perp.lean", "Perp.lean", "Perpetual markets: Valid, Promises and the theorem bound"),
   ("onchain/BoundPerp.lean", "BoundPerp.lean", "The perp market on chain, compiled to sBPF by lean-svm"),
   ("lean/Bound/Web/Api.lean", "Api.lean", "The public JSON API under /v1"),
   ("lean/Bound/Web/Devnet.lean", "Devnet.lean", "Reads BoundPerp on devnet, checks it against the model and compiles the transactions a wallet signs"),
   ("onchain/BoundLaunch.lean", "BoundLaunch.lean", "The on-chain program, compiled to sBPF by lean-svm"),
   ("lean/Bound/Web/Coins.lean", "Coins.lean", "Reads every coin, checks each trade with step and compiles the transaction a wallet signs"),
   ("lean/Bound/Launchpads.lean", "Launchpads.lean", "Reads pump.fun, LaunchLab and Meteora DBC curves and judges them the same way"),
   ("lean/Bound/TxCheck.lean", "TxCheck.lean", "Reads the swap transaction Jupiter builds and checks it against the quote"),
   ("lean/Bound/Crypto.lean", "Crypto.lean", "SHA-256, base64 and program-derived addresses, proved off the curve"),
   ("lean/Bound/Web/Style.lean", "Style.lean", "The stylesheet as Lean data, rendered to CSS and checked for undefined variables"),
   ("lean/Deploy.lean", "Deploy.lean", "Deploys the programs to devnet and runs a test coin's whole life: keys, transactions and Ed25519 signatures in Lean"),
   ("lean/Bound/Gate.lean", "Gate.lean", "Authority policy and the three implications it proves"),
   ("lean/Bound/Web/Desk.lean", "Desk.lean", "What every page needs, read from the chain and decided in Lean"),
   ("lean/Serve.lean", "Serve.lean", "The web server: routes, cookies and static files")]

/-- The perp files, shown only with the perps. -/
def perpFiles : List String :=
  ["lean/Bound/Perp.lean", "onchain/BoundPerp.lean", "lean/Bound/Web/Devnet.lean"]

def sourceFiles : List (String × String × String) :=
  allSourceFiles.filter fun (p, _, _) => perpsShown || !perpFiles.contains p

def sourceSection (texts : List String) : String :=
  let files := sourceFiles.zip texts
  let radios := String.join (files.mapIdx fun i _ => s!"<input class='tab-radio' type='radio' name='src' id='src{i}'{if i == 0 then " checked" else ""}>")
  let tabs := String.join (files.mapIdx fun i ((_, name, _), _) => s!"<label for='src{i}' class='tab-label' role='tab'>{name}</label>")
  let panes := String.join (files.mapIdx fun i ((path, name, caption), text) =>
    s!"<div class='tab-pane' data-pane='{i}'><div class='editor-caption'><span>{caption}</span><span class='meta'>{(text.splitOn "\n").length} lines · <a href='/source/{path}' target='_blank' rel='noopener'>raw</a></span></div>{codeLines text s!"{name} source code"}</div>")
  let theorems := [("bound", "A valid launch keeps every promise, whatever is traded in whatever order"),
    ("launchpad_pass_implies", "A curve buy Lean allows still trades in SOL, is priced, and its quote is within what the curve can sell"),
    ("findProgramAddress_off_curve", "Every curve address Lean derives is off the ed25519 curve, so no key can sign for it"),
    ("tx_outflow_bounded", "An approved transaction moves no more SOL than you set"),
    ("esc_safe", "Text from outside can never open a tag or end an attribute on a page LeanPad serves")]
  "<section class='content-section' id='source'>" ++
  sectionHead "The Lean source" "The launchpad, the curve readers, the checks before a wallet signs and the server itself, read from the files LeanPad runs" ++
  s!"<div class='source-layout'><div class='panel editor tabs'>{radios}<div class='editor-top'><div class='editor-tabs' role='tablist'>{tabs}</div></div>{panes}</div>" ++
  "<aside class='proof-aside'><h3>Some of what is proved</h3>" ++ String.join (theorems.map fun (n, c) => s!"<div class='proof-item'><code>{n}</code><p>{c}</p></div>") ++
  "<div class='proof-boundary'><h3>Where the proof ends</h3><p>Lean does not verify the RPC provider, Jupiter's program, a launchpad's own program, liquidity persistence or future price. The launchpad proofs are about its model; LiteSVM tests that the program follows it.</p></div></aside></div></section>"

def venuesSection (pairs : Array Pair) : String :=
  let names := pairs.foldl (fun acc p => if acc.contains p.dex then acc else acc.push p.dex) #[]
  let venues := (names.map fun n =>
    let ps := pairs.filter (·.dex == n)
    (n, ps.size, ps.foldl (· + ·.volume24hUsd) 0, ps.foldl (· + ·.liquidityUsd) 0)).qsort (fun a b => a.2.2.1 > b.2.2.1) |>.extract 0 5
  let total := max 1 (venues.foldl (· + ·.2.2.1) 0)
  let rows := venues.toList.mapIdx fun i (n, count, vol, liq) =>
    let share := floatNat (vol / total * 100)
    s!"<div class='venue-row'><span class='venue-name'>{esc n}<small>{count} tokens</small></span><span class='venue-bar'><i class='{if i == 0 then "lead" else ""}' style='width:{max 2 share}%'></i><small>{share}%</small></span><span class='row-num'>{usd vol}</span><span class='row-num'>{usd liq}</span></div>"
  "<section class='content-section'>" ++ sectionHead "Venue activity" "The current sample grouped by reported DEX venue, ranked by 24h volume" ++
  "<div class='venue-list'><div class='venue-head'><span>Venue</span><span>Share of 24h volume</span><span>24h volume</span><span>Liquidity</span></div>" ++
  (if rows.isEmpty then "<div class='table-state'>Waiting for the feed</div>" else String.join rows) ++ "</div></section>"

def limitsSection (mainnet : Bool := false) : String :=
  let perpRow := [("Perps", "Every promise is proven about the model in Perp.lean, and the perps page runs that model at live Pyth prices. Positions are paper: BoundPerp, the on-chain program, is tested against the model in LiteSVM and not deployed.")]
  let rows := [("Mint facts", "Read from a confirmed Solana account at inspection time."),
    ("Authority result", "Decided in Lean. A pass entails the three selected authority conditions."),
    ("Launchpad curves", "Lean reads pump.fun, Raydium LaunchLab and Meteora DBC curve accounts itself and judges them with one verdict. It prices constant-product curves exactly and bounds the rest by their spot price; linear LaunchLab curves are refused."),
    ("Market figures", "Reported by DEX Screener. They are current observations, not guarantees."),
    ("Coverage", "Recent indexed profiles and boosts, plus direct inspection of any valid mint address."),
    ("Swap transaction", "Lean reads the bytes of the transaction Jupiter builds: who signs, which programs run, how much SOL leaves. It does not execute the Jupiter program."),
    ("Launchpad", "Every promise is proven about the model in Launch.lean. The Lean program on chain is tested against that model in LiteSVM" ++ (if mainnet then ", and nobody outside LeanPad has reviewed it." else " and is not deployed to mainnet.")),
    ("Trading", "A connected wallet can sign a Jupiter SOL-to-token buy after Lean approves a live quote and its transaction. No sells or automated orders.")]
  "<section class='content-section' id='limits'>" ++ sectionHead "What LeanPad checks, and what it does not" "The limits matter as much as the verdict" ++
  "<dl class='reality-list'>" ++ String.join ((rows ++ if perpsShown then perpRow else []).map fun (n, c) => s!"<div class='reality-row'><dt>{n}</dt><dd>{c}</dd></div>") ++ "</dl></section>"

/-! ## The token page and the guarded buy -/

def txFactsHtml (f : TxFacts) : String :=
  let rows := [("Signer", f.payerIsTaker && f.onlyTakerSigns, "Only your wallet signs and pays"),
    ("Programs", f.allProgramsKnown, "Compute budget, System, Token, ATA and Jupiter only"),
    ("Swap", f.jupiterCount == 1, s!"{f.jupiterCount} Jupiter route, {f.slippageBps} bps slippage, {f.platformFeeBps} bps platform fee"),
    ("SOL out", f.systemOnlyWraps, s!"{sol f.wrapLamports 9} SOL wrapped, the amount you set"),
    ("Token ops", f.tokenOnlySyncOrClose && f.ataOnlyCreates, "Sync, close and create-account only"),
    ("Priority fee", true, s!"{commas f.priorityLamports} lamports at most")]
  "<div class='tx-facts'><dt>Transaction, read by Lean</dt><dd>" ++
  String.join (rows.map fun (n, ok, c) => s!"<span class='{cls ok}'><b>{n}</b>{c}</span>") ++ "</dd></div>"

def reviewHtml (b : BuyCheck) : String :=
  match b.quote with
  | none => s!"<p class='trade-error' role='alert'>{esc b.reason}</p>"
  | some q =>
    let sym := esc b.symbol
    "<dl class='trade-review'>" ++
    s!"<div><dt>Route</dt><dd>{esc q.router}</dd></div><div><dt>Expected output</dt><dd>{tokenAmount q.outAmount b.decimals} {sym}</dd></div>" ++
    s!"<div><dt>Minimum output</dt><dd>{tokenAmount q.minimumOutput b.decimals} {sym}</dd></div><div><dt>Jupiter fee</dt><dd>{q.feeBps} bps</dd></div>" ++
    s!"<div class='trade-verdict'><dt>Lean quote check</dt><dd class='{cls b.approved}'><span class='turnstile'>⊢</span> {if b.approved then "Within your limits" else esc b.reason}</dd></div>" ++
    String.join (b.checks.filter (!·.2) |>.map fun (n, _) => s!"<div><dt>{n}</dt><dd class='fail'>Outside your limits</dd></div>") ++
    ((b.tx.map txFactsHtml).getD "") ++
    ((b.curve.map fun (r, v) => s!"<div class='trade-curve'><dt>{r.pad.name} curve</dt><dd>Lean allows up to {tokenAmount v.maxOut b.decimals} {sym} for this spend{if v.quoteWithinCurve then ", and the quote is within it" else ", and the quote is above it"}</dd></div>").getD "") ++
    "</dl>"

def preparedHtml (b : BuyCheck) : String :=
  reviewHtml b ++
  (if b.approved && !b.id.isEmpty then
    s!"<div class='trade-actions'><button class='button-primary wide' type='button' data-sign='{b.id}'>Sign and submit buy</button></div><p class='trade-note'>Wallet approval sends a real Solana mainnet swap. The quote expires 30 seconds after it is prepared.</p>"
  else "")

def executedHtml (e : Executed) : String :=
  let title := if e.status == "Success" then "Swap confirmed" else s!"Swap {esc e.status.toLower}"
  let link := if e.signature.isEmpty then "" else s!"<a href='https://explorer.solana.com/tx/{esc e.signature}' target='_blank' rel='noopener'>View transaction {iExternal}</a>"
  s!"<p class='trade-message'>{title}{if e.error.isEmpty then "" else s!": {esc e.error}"}{link}</p>"

structure BuyForm where
  amount : String := "0.01"
  slippage : String := "100"
  fee : String := "50"

def tradePanel (c : Ctx) (mint : String) (d : Decision) (form : BuyForm) (quote : Option (Except String BuyCheck)) : String :=
  let sym := esc ((d.facts.pair.map (·.symbol)).getD "token")
  let field (lbl name value unit : String) (extra : String := "") :=
    s!"<label{extra}>{lbl}<span class='unit-input'><input name='{name}' inputmode='decimal' value='{esc value}'><span>{unit}</span></span></label>"
  let result := match quote with
    | some (.ok b) => reviewHtml b ++ (if b.approved then "<p class='trade-note'>Live quote only. Connect a funded wallet for a signable transaction.</p>" else "")
    | some (.error e) => s!"<p class='trade-error' role='alert'>{esc e}</p>"
    | none => ""
  let disabled := if d.pass then "" else " disabled"
  s!"<section class='panel trade-panel' id='buy' aria-label='Lean guarded buy'><div class='trade-head'><h3>Guarded buy</h3><span class='meta'>SOL → {sym}</span></div>" ++
  "<p class='trade-copy'>Set the bounds. Lean checks the live quote and the transaction against them before your wallet signs.</p>" ++
  s!"<form class='trade-form' method='get' action='/token/{mint}#buy' data-mint='{mint}'><div class='trade-fields'>" ++
  field "Spend" "amount" form.amount "SOL" " class='trade-spend'" ++ field "Max slippage" "slippage" form.slippage "bps" ++ field "Max Jupiter fee" "fee" form.fee "bps" ++ "</div>" ++
  s!"<p class='trade-note'>Your mint rules and the {usdNat c.rules.minLiquidity} minimum liquidity also apply.</p><p class='trade-wallet' data-wallet hidden></p>" ++
  (if d.pass then "" else "<p class='trade-message'>Every rule, including the liquidity minimum, must pass before a buy can be prepared.</p>") ++
  s!"<div class='trade-actions'><button class='button-secondary' type='submit' name='quote' value='1'{disabled}>Check live quote</button><button class='button-primary' type='button' data-prepare{disabled}>Connect wallet and prepare {iArrow}</button></div></form>" ++
  s!"<div data-result>{result}</div><p class='trade-error' role='alert' data-error hidden></p></section>"

def tokenPage (c : Ctx) (mint : String) (d : Except String Decision) (form : BuyForm) (quote : Option (Except String BuyCheck)) : String :=
  match d with
  | .error e =>
    "<section class='content-section token-page'>" ++ s!"<a class='text-link back' href='/'>← All tokens</a><div class='token-head'>{avatar "?" "" 48}<div><h1>Mint inspection</h1><code>{esc mint}</code></div></div><div class='panel'>{goalWait e true}</div></section>"
  | .ok d =>
    let p := d.facts.pair
    let sym := (p.map (·.symbol)).getD "Mint"
    let metric (k v : String) (vc : String := "") := s!"<div><dt>{k}</dt><dd class='{vc}'>{v}</dd></div>"
    let metrics := match p with
      | some p => s!"<dl class='metric-grid'>{metric "Market cap" (usd p.marketCapUsd)}{metric "Liquidity" (liquidityText p)}{metric "24h volume" (usd p.volume24hUsd)}{metric "1h change" (pct p.change1h) (changeCls p.change1h)}</dl>"
      | none => ""
    let program := if d.facts.token2022 then "Token-2022" else "SPL Token"
    "<section class='content-section token-page'>" ++
    s!"<a class='text-link back' href='/'>← All tokens</a><div class='token-head'>{avatar sym ((p.map (·.image)).getD "") 48}<div><h1>{esc sym}</h1><span>{esc ((p.map (·.name)).getD "")}</span><code>{mint}</code></div></div>" ++
    s!"<div class='token-grid'><div class='token-main'><div class='panel goal'><div class='goal-head'><div class='goal-title'><strong>{verdictTitle d}</strong><span>{program} · {d.facts.decoded.decimals} decimals · supply {tokenAmount d.facts.decoded.supply d.facts.decoded.decimals}</span></div><span class='goal-engine'>Lean 4</span></div>{goalView c.rules d}</div>" ++
    metrics ++
    s!"<a class='explorer-link' href='https://explorer.solana.com/address/{mint}' target='_blank' rel='noopener'>View mint on Solana Explorer {iExternal}</a>" ++
    "<p class='drawer-note'>Lean decides the authority gate and reads the launchpad curve. Pool liquidity off a curve comes from DEX Screener. This verdict is a snapshot, not a trading guarantee.</p></div>" ++
    tradePanel c mint d form quote ++ "</div></section>"

end Bound.Web
