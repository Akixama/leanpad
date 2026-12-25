//! BoundLaunch in LiteSVM, against the real SPL Token program.
//!
//! 1. Launches that break a rule are refused: a freeze authority, a mint someone else controls,
//!    a fee over 1%, a PDA that is not the curve's, a pool reserve too small to open the pool.
//! 2. A good launch mints the whole supply once and revokes the mint authority.
//! 3. Random buys, sells and claims run on the curve. After each one the curve account is compared
//!    with `Bound.Launch.step`, written again here on u128, and every step goes to `build/trace.txt`
//!    so Lean's own model can replay it (`CheckTrace.lean`).
//! 4. The curve graduates, then refuses every buy and sell. Only the creator can claim fees.
//! 5. A stranger migrates it. The pool keeps the real SOL and the tokens that price it at the curve's
//!    last price, and the rest is burned. A second migration is refused.
//! 6. Random trading in the pool, checked against the model the same way.
//!
//! With `attack` it sends broken inputs along the way instead of writing the trace (`attack.rs`).

mod attack;

use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::{address, Address},
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::{fmt::Write as _, path::PathBuf},
};

const SPL_TOKEN_ID: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const SYSTEM_PROGRAM_ID: Address = address!("11111111111111111111111111111111");
const CURVE_SIZE: usize = 224;
const CURVE_RENT: u64 = 10_000_000;

const V_SOL: u64 = 30_000_000_000;
const V_TOK: u64 = 1_073_000_000_000_000;
const SUPPLY: u64 = 793_100_000_000_000;
const POOL: u64 = 279_900_000_000_000;
const TOTAL: u64 = SUPPLY + POOL;
const FEE_BPS: u64 = 100;
const GRAD_SOL: u64 = 6_000_000_000;

fn build_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..").join("build")
}

fn send(svm: &mut LiteSVM, payer: &Keypair, signers: &[&Keypair], ix: Instruction) -> Result<u64, String> {
    svm.expire_blockhash();
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let mut all: Vec<&Keypair> = vec![payer];
    all.extend_from_slice(signers);
    let tx = Transaction::new(&all, msg, svm.latest_blockhash());
    svm.send_transaction(tx)
        .map(|m| m.compute_units_consumed)
        .map_err(|e| format!("{:?}", e.err))
}

fn create_mint(svm: &mut LiteSVM, payer: &Keypair, mint_auth: Address, freeze: Option<Address>) -> Address {
    let mint = Address::new_unique();
    svm.set_account(mint, Account { lamports: 10_000_000, data: vec![0u8; 82], owner: SPL_TOKEN_ID, ..Default::default() })
        .unwrap();
    let mut data = vec![20u8, 6];
    data.extend_from_slice(mint_auth.as_ref());
    match freeze {
        Some(f) => {
            data.push(1);
            data.extend_from_slice(f.as_ref());
        }
        None => data.push(0),
    }
    let ix = Instruction { program_id: SPL_TOKEN_ID, accounts: vec![AccountMeta::new(mint, false)], data };
    send(svm, payer, &[], ix).expect("InitializeMint2");
    mint
}

fn create_token_account(svm: &mut LiteSVM, payer: &Keypair, mint: Address, owner: Address) -> Address {
    let acc = Address::new_unique();
    svm.set_account(acc, Account { lamports: 10_000_000, data: vec![0u8; 165], owner: SPL_TOKEN_ID, ..Default::default() })
        .unwrap();
    let mut data = vec![18u8];
    data.extend_from_slice(owner.as_ref());
    let ix = Instruction {
        program_id: SPL_TOKEN_ID,
        accounts: vec![AccountMeta::new(acc, false), AccountMeta::new_readonly(mint, false)],
        data,
    };
    send(svm, payer, &[], ix).expect("InitializeAccount3");
    acc
}

fn token_balance(svm: &LiteSVM, acc: &Address) -> u64 {
    let d = &svm.get_account(acc).unwrap().data;
    u64::from_le_bytes(d[64..72].try_into().unwrap())
}

fn u64_at(d: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(d[off..off + 8].try_into().unwrap())
}

/// `Bound.Launch.State`, read from the curve account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct State {
    v_sol: u128,
    v_tok: u128,
    real_sol: u128,
    sold: u128,
    held: u128,
    burned: u128,
    fees: u128,
    vault: u128,
    complete: bool,
    migrated: bool,
}

impl State {
    fn start() -> Self {
        State {
            v_sol: V_SOL as u128,
            v_tok: V_TOK as u128,
            real_sol: 0,
            sold: 0,
            held: TOTAL as u128,
            burned: 0,
            fees: 0,
            vault: 0,
            complete: false,
            migrated: false,
        }
    }
    fn line(&self) -> String {
        format!(
            "{} {} {} {} {} {} {} {} {} {}",
            self.v_sol,
            self.v_tok,
            self.real_sol,
            self.sold,
            self.held,
            self.burned,
            self.fees,
            self.vault,
            self.complete as u8,
            self.migrated as u8
        )
    }
    fn open(&self) -> bool {
        !self.complete || self.migrated
    }
}

/// The curve account as the model's state. `held` is what the account's own numbers say the program holds;
/// the test checks it against the real token account separately.
fn read_state(svm: &LiteSVM, curve: &Address) -> State {
    let acc = svm.get_account(curve).unwrap();
    let d = &acc.data;
    let sold = u64_at(d, 96) as u128;
    let burned = u64_at(d, 216) as u128;
    State {
        v_sol: u64_at(d, 72) as u128,
        v_tok: u64_at(d, 80) as u128,
        real_sol: u64_at(d, 88) as u128,
        sold,
        held: TOTAL as u128 - sold - burned,
        burned,
        fees: u64_at(d, 128) as u128,
        vault: (acc.lamports - CURVE_RENT) as u128,
        complete: d[3] == 1,
        migrated: d[4] == 1,
    }
}

fn fee_of(amount: u128) -> u128 {
    amount * FEE_BPS as u128 / 10000
}

/// `Bound.Launch.step`, on u128.
fn model_buy(s: State, lamports: u128, min_out: u128) -> Option<State> {
    let fee = fee_of(lamports);
    let net = lamports - fee;
    let out = net * s.v_tok / (s.v_sol + net);
    if s.open() && lamports > 0 && out > 0 && out < s.v_tok && min_out <= out
        && (s.migrated || s.sold + out <= SUPPLY as u128)
    {
        Some(State {
            v_sol: s.v_sol + net,
            v_tok: s.v_tok - out,
            real_sol: s.real_sol + net,
            sold: s.sold + out,
            held: s.held - out,
            fees: s.fees + fee,
            vault: s.vault + lamports,
            complete: s.complete || GRAD_SOL as u128 <= s.real_sol + net,
            ..s
        })
    } else {
        None
    }
}

fn model_sell(s: State, t: u128, min_out: u128) -> Option<State> {
    let gross = t * s.v_sol / (s.v_tok + t);
    let fee = fee_of(gross);
    let net = gross - fee;
    if s.open() && t > 0 && t <= s.sold && gross <= s.real_sol && gross < s.v_sol && net > 0 && min_out <= net {
        Some(State {
            v_sol: s.v_sol - gross,
            v_tok: s.v_tok + t,
            real_sol: s.real_sol - gross,
            sold: s.sold - t,
            held: s.held + t,
            fees: s.fees + fee,
            vault: s.vault - net,
            ..s
        })
    } else {
        None
    }
}

fn model_claim(s: State) -> State {
    State { fees: 0, vault: s.vault - s.fees, ..s }
}

fn model_migrate(s: State) -> Option<State> {
    let tokens = s.real_sol * s.v_tok / s.v_sol;
    if s.complete && !s.migrated && tokens > 0 && tokens <= s.held && s.real_sol > 0 {
        Some(State {
            v_sol: s.real_sol,
            v_tok: tokens,
            held: tokens,
            burned: s.burned + (s.held - tokens),
            migrated: true,
            ..s
        })
    } else {
        None
    }
}

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

struct Env {
    svm: LiteSVM,
    payer: Keypair,
    program_id: Address,
}

impl Env {
    fn new_curve(&mut self) -> (Address, Address, u8) {
        let curve = Address::new_unique();
        self.svm
            .set_account(curve, Account {
                lamports: CURVE_RENT,
                data: vec![0u8; CURVE_SIZE],
                owner: self.program_id,
                ..Default::default()
            })
            .unwrap();
        let (pda, bump) = Address::find_program_address(&[b"bndl", curve.as_ref()], &self.program_id);
        (curve, pda, bump)
    }

    #[allow(clippy::too_many_arguments)]
    fn launch_ix(
        &self,
        creator: &Keypair,
        curve: Address,
        pda: Address,
        bump: u8,
        mint: Address,
        curve_ata: Address,
        fee_bps: u64,
        pool: u64,
    ) -> Instruction {
        let mut data = vec![0u8, bump];
        for v in [V_SOL, V_TOK, SUPPLY, fee_bps, GRAD_SOL, pool] {
            data.extend_from_slice(&v.to_le_bytes());
        }
        Instruction {
            program_id: self.program_id,
            accounts: vec![
                AccountMeta::new(creator.pubkey(), true),
                AccountMeta::new(curve, false),
                AccountMeta::new_readonly(pda, false),
                AccountMeta::new(mint, false),
                AccountMeta::new(curve_ata, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            ],
            data,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn launch(
        &mut self,
        creator: &Keypair,
        curve: Address,
        pda: Address,
        bump: u8,
        mint: Address,
        curve_ata: Address,
        fee_bps: u64,
        pool: u64,
    ) -> Result<u64, String> {
        let ix = self.launch_ix(creator, curve, pda, bump, mint, curve_ata, fee_bps, pool);
        let payer = self.payer.insecure_clone();
        send(&mut self.svm, &payer, &[creator], ix)
    }
}

fn main() {
    if std::env::args().any(|a| a == "attack") {
        let mut tally = attack::Tally::default();
        for seed in 1..=20 {
            run(seed * 11, Some(&mut tally));
        }
        tally.report();
    } else {
        run(0xB0D5_1A0C, None);
    }
}

fn run(seed: u64, mut attacks: Option<&mut attack::Tally>) {
    let so = std::fs::read(build_dir().join("bound_launch.so")).expect("build/bound_launch.so: build it first");
    let mut env = Env { svm: LiteSVM::new(), payer: Keypair::new(), program_id: Address::new_unique() };
    env.svm.add_program(env.program_id, &so).expect("load bound_launch.so");
    let payer_pk = env.payer.pubkey();
    env.svm.airdrop(&payer_pk, 100_000_000_000).unwrap();
    let creator = Keypair::new();
    env.svm.airdrop(&creator.pubkey(), 1_000_000_000).unwrap();
    let payer = env.payer.insecure_clone();
    let mut passed = 0;

    // 1. Launches that break a rule are refused
    {
        let (curve, pda, bump) = env.new_curve();
        let mint = create_mint(&mut env.svm, &payer, pda, Some(creator.pubkey()));
        let ata = create_token_account(&mut env.svm, &payer, mint, pda);
        assert!(env.launch(&creator, curve, pda, bump, mint, ata, FEE_BPS, POOL).is_err(), "a freeze authority must be refused");
        passed += 1;
    }
    {
        let (curve, pda, bump) = env.new_curve();
        let mint = create_mint(&mut env.svm, &payer, creator.pubkey(), None);
        let ata = create_token_account(&mut env.svm, &payer, mint, pda);
        assert!(env.launch(&creator, curve, pda, bump, mint, ata, FEE_BPS, POOL).is_err(), "a mint the creator controls must be refused");
        passed += 1;
    }
    {
        let (curve, pda, bump) = env.new_curve();
        let mint = create_mint(&mut env.svm, &payer, pda, None);
        let ata = create_token_account(&mut env.svm, &payer, mint, pda);
        assert!(env.launch(&creator, curve, pda, bump, mint, ata, 500, POOL).is_err(), "a 5% fee must be refused");
        passed += 1;
    }
    {
        let (curve, pda, bump) = env.new_curve();
        let mint = create_mint(&mut env.svm, &payer, pda, None);
        let ata = create_token_account(&mut env.svm, &payer, mint, pda);
        let short = V_TOK - SUPPLY - 1;
        assert!(env.launch(&creator, curve, pda, bump, mint, ata, FEE_BPS, short).is_err(), "a pool reserve below the curve's must be refused");
        passed += 1;
    }
    {
        let (curve, _pda, _bump) = env.new_curve();
        let (other, obump) = Address::find_program_address(&[b"bndl", Address::new_unique().as_ref()], &env.program_id);
        let mint = create_mint(&mut env.svm, &payer, other, None);
        let ata = create_token_account(&mut env.svm, &payer, mint, other);
        assert!(env.launch(&creator, curve, other, obump, mint, ata, FEE_BPS, POOL).is_err(), "another curve's PDA must be refused");
        passed += 1;
    }

    // 2. A good launch: the whole supply minted once, mint authority revoked, nobody can freeze
    let (curve, pda, bump) = env.new_curve();
    let mint = create_mint(&mut env.svm, &payer, pda, None);
    let curve_ata = create_token_account(&mut env.svm, &payer, mint, pda);
    if let Some(tally) = attacks.as_deref_mut() {
        let ix = env.launch_ix(&creator, curve, pda, bump, mint, curve_ata, FEE_BPS, POOL);
        let target = attack::Target { svm: &env.svm, payer: &payer, curve, curve_ata };
        target.attack(&[("launch", ix, creator.insecure_clone())], &mut Lcg(seed), tally);
    }
    let cu_launch = env.launch(&creator, curve, pda, bump, mint, curve_ata, FEE_BPS, POOL).expect("launch");
    {
        let m = env.svm.get_account(&mint).unwrap().data;
        assert_eq!(u32::from_le_bytes(m[0..4].try_into().unwrap()), 0, "mint authority must be revoked");
        assert_eq!(u64_at(&m, 36), TOTAL, "the whole supply is minted once");
        assert_eq!(u32::from_le_bytes(m[46..50].try_into().unwrap()), 0, "no freeze authority");
        assert_eq!(token_balance(&env.svm, &curve_ata), TOTAL);
        assert_eq!(read_state(&env.svm, &curve), State::start());
        assert!(env.launch(&creator, curve, pda, bump, mint, curve_ata, FEE_BPS, POOL).is_err(), "a curve launches once");
        passed += 1;
    }

    // 3. Random trading, checked against the model after every step
    let traders: Vec<Keypair> = (0..4).map(|_| Keypair::new()).collect();
    let mut atas = Vec::new();
    for t in &traders {
        env.svm.airdrop(&t.pubkey(), 50_000_000_000).unwrap();
        atas.push(create_token_account(&mut env.svm, &payer, mint, t.pubkey()));
    }
    let buy_ix = |buyer: &Address, ata: &Address, lamports: u64, min_out: u64| -> Instruction {
        let mut data = vec![1u8];
        data.extend_from_slice(&lamports.to_le_bytes());
        data.extend_from_slice(&min_out.to_le_bytes());
        Instruction {
            program_id: env.program_id,
            accounts: vec![
                AccountMeta::new(*buyer, true),
                AccountMeta::new(curve, false),
                AccountMeta::new_readonly(pda, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new(curve_ata, false),
                AccountMeta::new(*ata, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data,
        }
    };
    let sell_ix = |seller: &Address, ata: &Address, tokens: u64, min_out: u64| -> Instruction {
        let mut data = vec![2u8];
        data.extend_from_slice(&tokens.to_le_bytes());
        data.extend_from_slice(&min_out.to_le_bytes());
        Instruction {
            program_id: env.program_id,
            accounts: vec![
                AccountMeta::new(*seller, true),
                AccountMeta::new(curve, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new(*ata, false),
                AccountMeta::new(curve_ata, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            ],
            data,
        }
    };
    let claim_ix = |who: &Address| -> Instruction {
        Instruction {
            program_id: env.program_id,
            accounts: vec![AccountMeta::new(*who, true), AccountMeta::new(curve, false)],
            data: vec![3u8],
        }
    };

    let migrate_ix = || -> Instruction {
        Instruction {
            program_id: env.program_id,
            accounts: vec![
                AccountMeta::new(curve, false),
                AccountMeta::new_readonly(pda, false),
                AccountMeta::new(mint, false),
                AccountMeta::new(curve_ata, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            ],
            data: vec![4u8],
        }
    };

    let mut trace = String::new();
    writeln!(trace, "launch {V_SOL} {V_TOK} {SUPPLY} {POOL} {FEE_BPS} {GRAD_SOL}").unwrap();
    let mut model = State::start();
    let mut rng = Lcg(seed);
    let mut attack_rng = Lcg(seed ^ 0x5EED);
    let (mut buys, mut sells, mut claims, mut refused) = (0, 0, 0, 0);
    let (mut cu_buy, mut cu_sell) = (0u64, 0u64);
    let mut step = 0;
    let mut pool_steps = 0;

    // One random trade or claim, sent on chain and run through the model; both must agree
    macro_rules! random_step {
        () => {{
            step += 1;
            let i = rng.below(traders.len() as u64) as usize;
            let who = traders[i].insecure_clone();
            let roll = rng.below(10);
            let (label, expected, result) = if roll < 6 {
                let lamports = 10_000_000 + rng.below(140_000_000);
                let quote = {
                    let net = lamports as u128 - fee_of(lamports as u128);
                    (net * model.v_tok / (model.v_sol + net)) as u64
                };
                // One in five asks for one token more than the curve gives: slippage must refuse it
                let min_out = if rng.below(5) == 0 { quote + 1 } else { quote };
                let exp = model_buy(model, lamports as u128, min_out as u128);
                let r = send(&mut env.svm, &payer, &[&who], buy_ix(&who.pubkey(), &atas[i], lamports, min_out));
                if let Ok(cu) = r { cu_buy = cu_buy.max(cu); buys += 1; }
                (format!("buy {lamports} {min_out}"), exp, r.is_ok())
            } else if roll < 9 {
                let held = token_balance(&env.svm, &atas[i]);
                let t = if held == 0 { 1 + rng.below(1000) } else { 1 + rng.below(held) };
                let gross = t as u128 * model.v_sol / (model.v_tok + t as u128);
                let quote = (gross - fee_of(gross)) as u64;
                let min_out = if rng.below(5) == 0 { quote + 1 } else { quote };
                let exp = model_sell(model, t as u128, min_out as u128);
                let r = send(&mut env.svm, &payer, &[&who], sell_ix(&who.pubkey(), &atas[i], t, min_out));
                if let Ok(cu) = r { cu_sell = cu_sell.max(cu); sells += 1; }
                (format!("sell {t} {min_out}"), exp, r.is_ok())
            } else {
                // Only the creator can claim
                assert!(send(&mut env.svm, &payer, &[&who], claim_ix(&who.pubkey())).is_err(), "a trader must not claim fees");
                let before = env.svm.get_account(&creator.pubkey()).unwrap().lamports;
                let r = send(&mut env.svm, &payer, &[&creator], claim_ix(&creator.pubkey()));
                let after = env.svm.get_account(&creator.pubkey()).unwrap().lamports;
                assert_eq!((after - before) as u128, model.fees, "a claim pays exactly the fees");
                claims += 1;
                ("claim".to_string(), Some(model_claim(model)), r.is_ok())
            };
            assert_eq!(expected.is_some(), result, "step {step} `{label}`: the program and the model disagree on success");
            if let Some(s) = expected {
                model = s;
            } else {
                refused += 1;
            }
            let chain = read_state(&env.svm, &curve);
            assert_eq!(chain, model, "step {step} `{label}`: the curve account differs from the model");
            assert_eq!(token_balance(&env.svm, &curve_ata) as u128, model.held, "step {step}: tokens the program holds");
            writeln!(trace, "{label} | {} | {}", if result { "ok" } else { "fail" }, chain.line()).unwrap();
        }};
    }

    macro_rules! attack {
        () => {
            if let Some(tally) = attacks.as_deref_mut() {
                // The trader with the most tokens, so a sell has something to sell
                let i = (0..traders.len()).max_by_key(|i| token_balance(&env.svm, &atas[*i])).unwrap();
                let who = &traders[i];
                let half = (token_balance(&env.svm, &atas[i]) / 2).max(1);
                let bases = [
                    ("buy", buy_ix(&who.pubkey(), &atas[i], 50_000_000, 0), who.insecure_clone()),
                    ("sell", sell_ix(&who.pubkey(), &atas[i], half, 0), who.insecure_clone()),
                    ("claim", claim_ix(&creator.pubkey()), creator.insecure_clone()),
                    ("migrate", migrate_ix(), who.insecure_clone()),
                ];
                attack::Target { svm: &env.svm, payer: &payer, curve, curve_ata }.attack(&bases, &mut attack_rng, tally);
            }
        };
    }

    // 3. Random trading on the curve
    while !model.complete && step < 600 {
        random_step!();
        if step == 20 {
            attack!();
        }
    }
    attack!();
    assert!(model.complete, "the curve should graduate within the run");
    passed += 1;

    // 4. Graduated: no buy, no sell, no early migration slips through; the creator can still claim
    let who = traders[0].insecure_clone();
    assert!(send(&mut env.svm, &payer, &[&who], buy_ix(&who.pubkey(), &atas[0], 50_000_000, 0)).is_err(), "no buy after graduation");
    let held = token_balance(&env.svm, &atas[0]).max(1);
    assert!(send(&mut env.svm, &payer, &[&who], sell_ix(&who.pubkey(), &atas[0], held, 0)).is_err(), "no sell after graduation");
    assert_eq!(read_state(&env.svm, &curve), model, "refused trades change nothing");
    writeln!(trace, "buy 50000000 0 | fail | {}", model.line()).unwrap();
    writeln!(trace, "sell {held} 0 | fail | {}", model.line()).unwrap();
    send(&mut env.svm, &payer, &[&creator], claim_ix(&creator.pubkey())).expect("claim after graduation");
    model = model_claim(model);
    assert_eq!(read_state(&env.svm, &curve), model);
    writeln!(trace, "claim | ok | {}", model.line()).unwrap();
    passed += 1;

    // 5. A stranger migrates: only the fee payer signs, and nobody from the launch is involved
    let stranger = Keypair::new();
    env.svm.airdrop(&stranger.pubkey(), 1_000_000_000).unwrap();
    let last_curve = model;
    let expected = model_migrate(model).expect("the model migrates a graduated curve");
    let cu_migrate = send(&mut env.svm, &stranger, &[], migrate_ix()).expect("anyone can migrate a graduated curve");
    model = expected;
    assert_eq!(read_state(&env.svm, &curve), model, "migration: the curve account differs from the model");
    assert_eq!(token_balance(&env.svm, &curve_ata) as u128, model.held, "the pool holds exactly its reserve");
    let supply_now = u64_at(&env.svm.get_account(&mint).unwrap().data, 36) as u128;
    assert_eq!(supply_now, TOTAL as u128 - model.burned, "the rest is burned, so the mint's supply drops by it");
    assert_eq!(model.v_sol, last_curve.real_sol, "every lamport of the curve goes into the pool");
    assert!(last_curve.v_sol * model.v_tok <= model.v_sol * last_curve.v_tok, "the pool opens at no lower a price");
    writeln!(trace, "migrate | ok | {}", model.line()).unwrap();
    assert!(send(&mut env.svm, &stranger, &[], migrate_ix()).is_err(), "a curve migrates once");
    writeln!(trace, "migrate | fail | {}", model.line()).unwrap();
    assert_eq!(read_state(&env.svm, &curve), model);
    passed += 1;
    let (pool_sol, pool_tok, burned) = (model.v_sol, model.v_tok, model.burned);

    // 6. Random trading in the pool
    while pool_steps < 160 {
        pool_steps += 1;
        random_step!();
        if pool_steps == 80 {
            attack!();
        }
    }
    assert!(model.migrated && model.real_sol > 0 && model.v_tok > 0, "the pool never drains");
    assert_eq!(model.v_sol, model.real_sol, "the pool trades on real reserves");
    passed += 1;

    if attacks.is_some() {
        return;
    }
    std::fs::write(build_dir().join("trace.txt"), &trace).unwrap();
    let report = format!(
        "{{\"soBytes\":{},\"checks\":{passed},\"refusedLaunches\":5,\"steps\":{step},\"poolSteps\":{pool_steps},\"buys\":{buys},\"sells\":{sells},\"claims\":{claims},\"refused\":{refused},\"graduatedRealSol\":\"{}\",\"poolSol\":\"{pool_sol}\",\"poolTokens\":\"{pool_tok}\",\"burned\":\"{burned}\",\"cuLaunch\":{cu_launch},\"cuBuyMax\":{cu_buy},\"cuSellMax\":{cu_sell},\"cuMigrate\":{cu_migrate}}}",
        so.len(),
        last_curve.real_sol
    );
    std::fs::write(build_dir().join("litesvm.json"), report).unwrap();
    println!(
        "[PASS] BoundLaunch | {passed} checks | .so = {} B | {step} random steps ({pool_steps} in the pool): {buys} buys, {sells} sells, {claims} claims, {refused} refused | \
         graduated at {} lamports, pool {pool_sol} lamports / {pool_tok} tokens, {burned} burned | CUs: launch={cu_launch}, buy<={cu_buy}, sell<={cu_sell}, migrate={cu_migrate}",
        so.len(),
        last_curve.real_sol
    );
}
