import Bound.Web.Pages

/-!
# The public API

Read-only JSON under `/v1`, answered by the same Lean code that draws the pages. No key and no
account. Every check here is the one the pages make: the API only changes the format.
-/

namespace Bound.Web
open Lean Bound.Html

/-- Every endpoint, for the index and for the page. -/
def apiEndpoints : List (String × String × String) :=
  [("/v1", "/v1", "This index: the Lean version, the theorem count and every endpoint"),
   ("/v1/token/:mint", "/v1/token/EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v", "One mint: its authorities, its market and its launchpad curve, judged under the rules in the query"),
   ("/v1/feed", "/v1/feed", "The newest Solana tokens LeanPad watches, with DEX Screener's market figures"),
   ("/v1/launchpads", "/v1/launchpads", "Every pump.fun, LaunchLab and Meteora curve in the feed, read and judged by Lean"),
   ("/v1/launch", "/v1/launch?virtualSol=30&graduationSol=80", "A launch's numbers checked, with a certificate the Lean kernel checked for them"),
   ("/v1/coins", "/v1/coins", "Every coin launched on LeanPad's launch program, read from the chain"),
   ("/v1/coin/:curve", "/v1/coin/26bNHiTCwe6ms6BsUWp5PCKexg5RcosCxE1yJPzQhciX", "One coin: its curve, its price and its progress to graduation"),
   ("/v1/proofs", "/v1/proofs", "Every theorem and the axioms it rests on"),
   ("/v1/onchain", "/v1/onchain", "The launch program's test report from LiteSVM")]

def apiRulesNote : String :=
  "token and launchpads take blockMint, blockFreeze and blockUnassessed (1 or 0) and minLiquidity in USD. The defaults are 1, 1, 1 and 10000"

/-- The trader's rules, from the query instead of the cookie. -/
def apiRules (q : List (String × String)) : Rules :=
  let d : Rules := {}
  let flag (k : String) (dflt : Bool) : Bool := match lookup q k with
    | some "0" | some "false" => false
    | some "1" | some "true" => true
    | _ => dflt
  let minimum := ((lookup q "minLiquidity").bind String.toNat?).getD d.minLiquidity
  { blockMint := flag "blockMint" d.blockMint, blockFreeze := flag "blockFreeze" d.blockFreeze, blockUnassessed := flag "blockUnassessed" d.blockUnassessed, minLiquidity := min minimum 1000000000000 }

def apiLaunchInput (q : List (String × String)) : LaunchInput :=
  let d : LaunchInput := {}
  let g (k v : String) := (lookup q k).getD v
  { name := g "name" d.name, ticker := g "ticker" d.ticker, virtualSol := g "virtualSol" d.virtualSol, virtualTokens := g "virtualTokens" d.virtualTokens, curveSupply := g "curveSupply" d.curveSupply, poolReserve := g "poolReserve" d.poolReserve, feeBps := g "feeBps" d.feeBps, graduationSol := g "graduationSol" d.graduationSol, buySol := g "buySol" d.buySol }

def rulesJson (r : Rules) : Json := Json.mkObj
  [("blockMint", r.blockMint), ("blockFreeze", r.blockFreeze), ("blockUnassessed", r.blockUnassessed), ("minLiquidity", r.minLiquidity)]

def pairJson (p : Pair) : Json := Json.mkObj
  [("mint", p.mint), ("name", p.name), ("symbol", p.symbol), ("dex", p.dex), ("pair", p.pair),
   ("marketCapUsd", toJson p.marketCapUsd),
   ("liquidityUsd", if p.liquidityReported then toJson p.liquidityUsd else Json.null),
   ("volume24hUsd", toJson p.volume24hUsd), ("change1hPct", toJson p.change1h), ("onCurve", p.onCurve),
   ("createdAtMs", p.createdAt)]

def curveJson (c : CurveRead) (v : Option LaunchpadVerdict) : Json :=
  let read : List (String × Json) := match c.reading with
    | some r => [("read", true), ("quoteIsSol", r.quoteIsSol), ("graduated", r.graduated), ("raisedLamports", r.raised), ("progressBps", r.progressBps), ("tokensLeft", toString r.tokensLeft), ("pricing", r.pricing.describe)]
    | none => [("read", false)]
  let verdict : List (String × Json) := match v with
    | some v => [("liquidityUsd", v.liquidityUsd), ("liquidityPass", v.liquidityPass), ("tradable", v.tradable), ("priced", v.priced)]
    | none => []
  let head : List (String × Json) := [("launchpad", c.pad.name), ("account", c.key)]
  Json.mkObj (head ++ read ++ verdict)

def decisionJson (rules : Rules) (d : Decision) : Json :=
  let f := d.facts
  let m := f.decoded.facts
  let checks := Json.mkObj [("mintAuthority", d.mintOk), ("freezeAuthority", d.freezeOk), ("extensions", d.extensionsOk), ("authority", d.gate), ("market", d.marketPass)]
  Json.mkObj
    [("mint", f.mint), ("slot", f.slot), ("program", if f.token2022 then "token-2022" else "token"),
     ("supply", toString f.decoded.supply), ("decimals", f.decoded.decimals),
     ("mintAuthorityActive", m.mintAuthorityActive), ("freezeAuthorityActive", m.freezeAuthorityActive),
     ("extensionsAssessed", m.extensionsAssessed), ("extensions", toJson f.decoded.extensionTypes),
     ("rules", rulesJson rules), ("checks", checks), ("liquidityUsd", d.liquidityUsd), ("pass", d.pass),
     ("market", match f.pair with | some p => pairJson p | none => Json.null),
     ("launchpad", match f.curve with | some c => curveJson c d.verdict | none => Json.null)]

def launchJson (r : LaunchResult) : Json :=
  let l := r.launch
  let numbers := Json.mkObj [("virtualSol", l.virtualSol), ("virtualTokens", l.virtualTokens), ("curveSupply", l.curveSupply), ("poolReserve", l.poolReserve), ("feeBps", l.feeBps), ("graduationSol", l.graduationSol)]
  Json.mkObj
    [("name", r.input.name), ("ticker", r.input.ticker), ("units", "SOL amounts in lamports, token amounts in base units"),
     ("launch", numbers), ("valid", r.valid), ("checks", toJson r.checks), ("certified", r.certified),
     ("axioms", toJson r.axioms), ("openPricePerMillion", r.openPrice), ("firstBuyOut", r.firstOut),
     ("buysToGraduate", r.buys), ("lastPricePerMillion", r.lastPrice), ("poolPricePerMillion", r.poolPrice),
     ("certificate", r.certificate)]

/-- The audit as the site shows it: without the perp files while the perps are hidden. -/
def publicAudit (a : Json) : Json :=
  let theorems := (arr (a.getObjValD "theorems")).filter fun t => perpsShown || str t "module" != "Bound.Perp"
  let modules := (arr (a.getObjValD "modules")).filter fun m => perpsShown || m.getStr?.toOption != some "Bound.Perp"
  let bare := (theorems.filter fun t => (arr (t.getObjValD "axioms")).isEmpty).size
  let front : List (String × Json) :=
    [("lean", a.getObjValD "lean"), ("ok", a.getObjValD "ok"), ("modules", Json.arr modules),
     ("declarations", a.getObjValD "declarations"), ("theoremCount", theorems.size), ("restingOnNoAxiom", bare),
     ("problems", a.getObjValD "problems"), ("promises", a.getObjValD "promises")]
  let perps : List (String × Json) := if perpsShown then [("perpPromises", a.getObjValD "perpPromises")] else []
  let back : List (String × Json) := [("theorems", Json.arr theorems)]
  Json.mkObj (front ++ perps ++ back)

def apiIndex (audit : Option Json) : Json := Json.mkObj
  [("name", "LeanPad"), ("about", "Read-only JSON from LeanPad's Lean server. No key needed"), ("server", "Lean 4"),
   ("lean", Lean.versionString),
   ("theorems", match audit with | some a => (publicAudit a).getObjValD "theoremCount" | none => Json.null),
   ("rules", apiRulesNote),
   ("endpoints", Json.arr (apiEndpoints.toArray.map fun (p, _, w) => Json.mkObj [("path", p), ("what", w)]))]

def apiSection : String :=
  let rows := apiEndpoints.map fun (p, example_, w) =>
    s!"<div class='reality-row'><dt><a class='text-link' href='{example_}'><code>{esc p}</code></a></dt><dd>{esc w}</dd></div>"
  "<section class='content-section' id='api'>" ++
  sectionHead "A public API" "Read-only JSON from the same Lean code that draws these pages. Every request is a GET. No key, no account" ++
  "<dl class='reality-list'>" ++ String.join rows ++ "</dl>" ++
  s!"<p class='proof-boundary'>{esc apiRulesNote}.</p></section>"

end Bound.Web
