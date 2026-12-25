# LeanPad

LeanPad is a Solana desk and launchpad written in Lean 4, down to the web server and the pages it serves. Its Lean code keeps the project's first name, Bound: the `Bound` namespace, the `lean/Bound/` folder and the on-chain program BoundLaunch.

- **Desk.** Before a wallet signs a SOL-to-token buy, Lean reads the token's mint account and its bonding curve, and decodes the exact transaction Jupiter built. It checks all of them against the trader's rules.
- **Launchpads.** Lean reads the curve accounts of pump.fun, Raydium LaunchLab and Meteora DBC itself and judges every one of them with the same verdict, so one set of rules covers every launchpad.
- **Launchpad.** Every rule of a coin is a theorem. A creator states the numbers. Lean decides whether they are valid, writes the coin's certificate and proves twenty promises about it, from the first trade on the curve to the last trade in the pool it graduates into. The on-chain program is written in Lean too, compiled to Solana bytecode with [lean-svm](https://github.com/aeyakovenko/lean-svm).

## Run

Use Lean 4.36.0 with Lake, and `curl` on `PATH`. If `lean` is not on `PATH`, set `BOUND_LEAN` to the executable.

```powershell
cd lean; lake build; cd ..
lean/.lake/build/bin/bound
```

Then open http://127.0.0.1:4173/. `lake build` checks every proof and builds the server, a native Lean program. Run it from the repository root: it serves the wallet script and fonts from `static/` and shows the source files beside the proofs. `PORT`, `BOUND_RPC` and `JUPITER_API_KEY` are optional.

The proof audit also runs on its own. It exits 1 if any proof rests on `sorry`, on a new axiom or on `native_decide`:

```powershell
cd lean; $env:LEAN_PATH = ".lake/build/lib/lean"; lean --run Audit.lean
```

The on-chain program has its own check (Lean, Rust 1.97.1, lean-svm cloned into `onchain/vendor/lean-svm`, see `onchain/lakefile.toml`):

```powershell
sh onchain/check.sh
```

## The launchpad

`lean/Bound/Launch.lean` is the model:

```lean
def launch : Launch :=
  { virtualSol := 30000000000, virtualTokens := 1073000000000000, curveSupply := 793100000000000,
    poolReserve := 279900000000000, feeBps := 100, graduationSol := 80000000000 }

theorem stated : launch.Valid := by decide
theorem proven : Promises launch := bound launch stated
```

A coin has two phases. On the curve it trades against virtual reserves until the real SOL reaches the graduation target. Then the curve locks until anyone sends `migrate`. The real SOL becomes the pool's SOL reserve, the pool keeps exactly the tokens that price it at the curve's last price, and every other token the program holds is burned. The pool is constant-product on real reserves and has no withdraw instruction, so its liquidity stays locked.

`Valid` holds twelve conditions, including a fee of at most 1%, a graduation target the curve can reach, and a pool reserve large enough that migration can never fail. `Promises` holds for any list of buys, sells, claims and migrations, in any order:

| Promise | What it says |
| --- | --- |
| `vault_always_covers` | The program holds every lamport of reserve and fees it owes |
| `supply_is_conserved` | Every token minted is held by the program, held by a trader or burned |
| `curve_sells_at_most_its_supply` | The curve never sells more than its supply |
| `never_below_open` | On the curve, the coin never trades below its opening price |
| `trades_never_lower_k` | No buy and no sell, on the curve or in the pool, lowers the product of the reserves |
| `never_runs_dry` | The token reserve never runs out |
| `locked_until_migration` | A graduated curve takes no buy and no sell until it migrates |
| `graduation_is_final` | Once graduated, always graduated |
| `migration_always_succeeds` | Once the curve graduates, anyone can migrate it, and it succeeds |
| `migration_keeps_every_lamport` | Every lamport of the curve goes into the pool, and none leaves |
| `pool_opens_at_curve_price` | The pool opens at no lower a price than the curve's last |
| `migration_burns_the_rest` | The pool holds exactly its reserve and every other token is burned, none sold |
| `migration_is_final` | Migration happens once, and the pool is final |
| `pool_never_drains` | The pool's reserves never reach zero |
| `liquidity_is_locked` | Only trades move the pool's reserves; claims take only fees |
| `buyer_gets_min` | A buy delivers at least the tokens asked for |
| `seller_gets_min` | A sell pays at least what was asked, never more than the real reserve |
| `fee_is_capped` | A trade pays at most 1% in fees |
| `claim_takes_only_fees` | A claim pays exactly the fees and leaves the reserve |
| `passes_bound_gate` | The mint a launch leaves passes LeanPad's strictest authority rules |

The Launch section lets anyone state a coin. The server writes its `Certificate.lean`, Lean checks it, and the page shows each condition and the axioms the proof rests on: `propext`, `Classical.choice` and `Quot.sound`, Lean's standard three. For the default launch Lean also previews the pool: 162 buys of 0.5 SOL graduate it at 80.19 SOL, and migration opens the pool with 80.19 SOL against 212.6 M tokens at the curve's last price, burning 79.5 M.

`onchain/BoundLaunch.lean` is the program: Launch, Buy, Sell, Claim and Migrate. A launch checks all twelve `Valid` conditions and accepts only a plain SPL mint with no freeze authority, whose mint authority is the curve's PDA and whose supply is zero. It mints the curve supply and pool reserve once and revokes the mint authority in the same instruction. Migrate takes no signer, burns the surplus with a PDA-signed SPL `Burn`, and reads what the program holds from its own state, so tokens sent to its account change nothing. lean-svm compiles it to a 19,352-byte sBPF program.

`onchain/test` runs it in LiteSVM against the real SPL Token program:
- It refuses five bad launches.
- It runs random buys, sells and claims until the curve graduates.
- It checks that the curve then refuses every trade.
- A stranger migrates it. The test checks the pool against the model, the mint's supply against the burn, and that a second migration fails.
- It runs 160 more random steps in the pool.

`cargo run --release -- attack`, from the same folder, sends the program 187,760 broken inputs over 20 random coins: cut-off and random data, extreme numbers, missing signatures, wrong accounts and corrupted curves. Cut-off data, a missing signature, and a missing, repeated, swapped, unknown or wrong-size account must be refused, and so must one with the wrong owner. After anything the program accepts on an honest curve, the curve's SOL must cover the reserve and the fees. The program must never die on a bad memory access. All of it holds in simulation, which is not a proof. No one outside LeanPad has reviewed the program.

`onchain/CheckTrace.lean` replays every instruction through `Bound.Launch.step` and writes the report the site shows. Last run: 286 instructions (226 ran, 60 refused, 162 after migration), every one matching the model. Compute: launch 5,040 CU, buy at most 3,196, sell at most 1,854, migrate 1,759.

### On devnet

BoundLaunch is deployed on Solana devnet as [`GEjbaeg1nourcgo2FQ4G89YgUC5P3xcJkWBpp4gfNwaT`](https://explorer.solana.com/address/GEjbaeg1nourcgo2FQ4G89YgUC5P3xcJkWBpp4gfNwaT?cluster=devnet). Anyone can launch and trade coins on it from the site, with free devnet SOL.

- **Compiled with `lean-svm build --certify`** at lean-svm `a57654c`. lean-svm checks its own work on this program: its translation from Lean's compiled form of the source to its own IR is validated, all 57 optimizer steps are validated, register allocation and code generation refine the optimized program, and no unverified peephole rewrite runs. The binary is 19,352 bytes, sha256 `9fcb9d18…39fe`. What this does not cover: lean-svm's separate read-bounds check, which looks for a proof that no read passes the end of an account's data, finds no certificate for this program, and BoundLaunch has no end-to-end theorem tying the bytes to `Bound.Launch.step`. The program checks every account's size before it reads its data. Both gaps are tested instead: the attacks above look for bad reads, and the replay below checks `step`.
- **Frozen.** After the test coin passed, the deployer set the upgrade authority to none ([transaction](https://explorer.solana.com/tx/2LjinXSm3UCAQccE4ddHncUC6MChQe3J2kYojCAnvu7nEkoRX3pGBYXpyJnkdhYwhnR9uGGMkYDDjCxuUuC8Nzkk?cluster=devnet)). Nobody, including LeanPad, can change the program. Every coin page reads ProgramData again and shows it.

On the site:

- **Launch.** Under a certified launch, the launch page has a Launch it on devnet panel. Lean checks the numbers again, builds the transaction and the wallet signs it. The curve, the mint and its token account all come from the wallet and a seed, so the wallet is the only signer. The coin's name and ticker go on chain as a memo. An optional first buy goes in the same transaction.
- **Trade.** `/coins` lists every coin the program holds. A coin's page (`/coin/:curve`) buys, sells, migrates a graduated curve, and claims the creator's fees. Each action passes `Bound.Launch.step` on the state Lean just read before a transaction is built, and the server refuses signed bytes that differ from it.
- **Checks.** On every coin page Lean reads the mint and the curve's token account and checks them against the curve: nobody can mint or freeze, the supply is what the curve says, the curve holds every token it has not sold, and its SOL covers the reserve and the fees.

Before it froze the program, the deployer ran a test coin through its whole life on devnet: launch, buy, sell, graduation, migration, a pool trade and a fee claim. After each step Lean read the curve back and required exactly the state `Bound.Launch.apply` gives. The transactions are in `onchain/devnet-launch.json`.

```powershell
cd lean; lake build deploy; cd ..
lean/.lake/build/bin/deploy launch          # deploy and run the test coin
lean/.lake/build/bin/deploy launch freeze   # the same, then remove the upgrade authority
```

The same binary passes `onchain/check.sh`: 281 random steps in LiteSVM, and Lean replays all 286 instructions through `Bound.Launch.step` with no difference.

It uses devnet-only keys in `onchain/.devnet-keys/`, which git ignores, or in `BOUND_DEVNET_KEYS`. `BOUND_DEVNET_RPC` sets the devnet RPC for the deployer and the server.

### On mainnet

The launch program is not on mainnet yet. The site and the deployer are ready for it, and stay on devnet until it is.

```sh
lean/.lake/build/bin/deploy mainnet <your wallet>
```

The command sends the file that passed on devnet, byte for byte, and refuses any other. It makes its own key in `onchain/.mainnet-keys/`, which git ignores, says how much SOL to send there (about 0.053) and asks before it spends it. Then it deploys, freezes the program, reads the bytes back and returns what is left to your wallet. If it stops halfway, run it again and it goes on from there. It was rehearsed end to end on devnet, including a run cut off in the middle.

It writes `onchain/mainnet-launch.json`, and a site that finds that file moves its coins to mainnet. `BOUND_LAUNCH_NET=devnet` keeps them on devnet, and `BOUND_LAUNCH_RPC` names the RPC node. Until someone outside LeanPad has reviewed the program, the site says so on every coin page, asks for a ticked box before a launch or a buy, launches coins that graduate at 5 SOL or less, and refuses a buy that would leave a coin holding more than 10 SOL. Selling is never held back. The site enforces this limit, the program does not.

## Every launchpad, one set of rules

DEX Screener reports no liquidity for a token still on a launchpad curve, so a liquidity rule alone would either block every new coin or let all of them through. LeanPad reads the curve itself:

| Launchpad | Where the curve is | How Lean bounds a buy |
| --- | --- | --- |
| pump.fun | `BondingCurve` at the mint's PDA, derived in Lean | Constant product: the exact output |
| Raydium LaunchLab | `PoolState` at the pair, with its `GlobalConfig` | Constant product exactly, fixed price by its spot price; linear curves are refused |
| Meteora DBC | `VirtualPool` at the pair, with its `PoolConfig` | The spot price from `sqrt_price`, which a buy only raises |

A curve counts only if the launchpad's program owns both accounts and the pool trades the mint it was found under. Its liquidity is the real SOL on it, valued in Lean at the live SOL price. The verdict is the same everywhere: the curve still trades, in SOL; Lean can price it; its liquidity meets your minimum; and the routed quote asks for no more than the curve can sell. `launchpad_pass_implies` states exactly that, and `unknown_never_allowed` proves Lean never allows a buy on a curve it cannot price. The Launchpads section runs this over every curve in the feed at once, with two batched account reads.

## The desk

| Module | What Lean does |
| --- | --- |
| `Bytes.lean` | Hex, little-endian integers, Solana compact-u16, base58 |
| `Crypto.lean` | SHA-256, base64 and program-derived addresses, proved off the ed25519 curve |
| `Mint.lean` | Decodes SPL and Token-2022 mint accounts, including extension tags |
| `Gate.lean` | Your mint authority, freeze authority and extension rules |
| `Curve.lean` | Decodes pump.fun bonding curves: progress, real SOL, curve liquidity, the most a buy can get |
| `Launchpads.lean` | Reads pump.fun, LaunchLab and Meteora DBC curves into one `CurveReading` and judges them with one verdict |
| `Trade.lean` | Checks the live quote against spend, slippage, fee, liquidity and minimum output |
| `Tx.lean` | Parses legacy and v0 Solana transaction messages from bytes |
| `TxCheck.lean` | Reads the Jupiter transaction: only your wallet signs and pays, only known programs, one swap with the quoted amounts, wrapped SOL equal to your spend, bounded priority fee |
| `Html.lean` | Escapes every outside string on every page, with a proof that escaped text cannot open a tag or end an attribute |
| `Web/Net.lean` | Solana RPC, DEX Screener and Jupiter over `curl`, with a short cache |
| `Web/Desk.lean` | Token facts, the verdict under your rules, every curve in the feed, guarded buys, the launch check |
| `Web/Pages.lean` | Every page, rendered as HTML |
| `Web/Coins.lean` | Reads every coin, checks each trade with `step` and compiles the transaction a wallet signs |
| `Web/Api.lean` | The public JSON API under `/v1` |
| `Serve.lean` | The server: routes, the rules cookie, static files |

The server uses Lean's own `Std.Http`. The pages need no script: search, sorting, the source tabs, the proofs and the rules dialog are all links, forms and CSS, and your rules live in a cookie. The one script, `static/wallet.js`, finds a wallet through the Wallet Standard and has it sign the transaction Lean approved. The server keeps the approved transaction message for 30 seconds and rejects a signed transaction whose message differs. The wallet signs locally, and LeanPad never sees a private key.

## API

Read-only JSON under `/v1`, answered by the same Lean code as the pages. Every request is a GET, with no key and no account, and any site may call it.

| Endpoint | Returns |
| --- | --- |
| `/v1` | The Lean version, the theorem count and every endpoint |
| `/v1/token/:mint` | One mint: its authorities, its market and its launchpad curve, judged under your rules |
| `/v1/feed` | The newest Solana tokens LeanPad watches |
| `/v1/launchpads` | Every pump.fun, LaunchLab and Meteora curve in the feed, read and judged by Lean |
| `/v1/launch` | A launch's numbers checked, with a certificate the Lean kernel checked for them |
| `/v1/coins` | Every coin on LeanPad's launch program on devnet |
| `/v1/coin/:curve` | One devnet coin: its curve, price and progress |
| `/v1/proofs` | Every theorem and the axioms it rests on |
| `/v1/onchain` | The launch program's LiteSVM test report |

`token` and `launchpads` take `blockMint`, `blockFreeze` and `blockUnassessed` (1 or 0) and `minLiquidity` in USD; the defaults are 1, 1, 1 and 10000. `launch` takes the same fields as the launch form. Lean checks one certificate at a time, so a second `launch` request during a check gets an error asking to retry.

```
curl http://127.0.0.1:4173/v1/token/EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v?blockFreeze=0
```

## Trust boundaries

- **What the proofs cover.** A theorem proves what it states. The proofs cover Lean's definitions and the facts given to them. They do not prove that the RPC or DEX Screener report honestly, that a route stays liquid, or that a wallet extension behaves.
- **The swap transaction.** Lean checks the bytes of the transaction Jupiter assembles. It does not execute Jupiter's program, so the economic effect of the route is checked against the quote, not proven.
- **Launchpad curves.** Lean decodes the account layouts each launchpad publishes, checked against live mainnet accounts. It does not run a launchpad's program. A spot-price bound is an upper bound, not the exact output, and fees only lower the real output further.
- **The on-chain program.** The launchpad's promises are proven about the model. That `BoundLaunch` follows it is tested in LiteSVM and replayed by Lean, not proven. It runs on devnet, where SOL has no value, and is not on mainnet. lean-svm is experimental.
- **The pool.** The pool is LeanPad's own constant-product pool inside the same program, not an external AMM. Its liquidity is locked because the program has no instruction that withdraws it.
- **The feed.** It is DEX Screener's recent profiles and boosts, not every launch.

## Lean share

Measured on 2026-12-09, after the stylesheet moved to Lean, over handwritten source, counting non-blank lines and excluding dependencies and build output:

| Language | Files | Lines | Share |
| --- | --- | --- | --- |
| Lean 4 | `lean/**/*.lean`, `onchain/*.lean` | 6,387 | 84% |
| Rust | `onchain/test/src/` (the LiteSVM tests) | 1,105 | 15% |
| JavaScript | `static/wallet.js` | 108 | 1% |
| Shell | `onchain/check.sh` | 15 | 0.2% |

By bytes, as GitHub counts, Lean is 88%. The stylesheet is Lean data in `lean/Bound/Web/Style.lean`, which the server renders to CSS. Lean checks on every build that every CSS variable a rule uses is defined. The Rust that remains drives LiteSVM, which runs the programs against the real SPL Token program. The transactions the page builds for your wallet are Lean. The server, the pages and every decision are Lean; JavaScript only connects the wallet.

## Next

1. Prove, not test, that `BoundLaunch` follows `Bound.Launch.step`, using lean-svm's certification.
2. Deploy BoundLaunch to mainnet, then let the desk buy its coins with a certificate shown beside the goal view.
