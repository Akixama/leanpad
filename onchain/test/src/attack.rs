//! Broken instructions, wrong accounts and corrupted numbers, sent to BoundLaunch at every stage of a coin.
//!
//! `cargo run --release -- attack` runs 20 random coins. On each it attacks a launch, the curve after 20 trades,
//! the graduated curve and the pool. Every input is simulated, so the coin goes on as if nothing was sent.
//!
//! - Cut-off data, a missing signature, and a missing, repeated, swapped, unknown or wrong-size account
//!   must be refused, and so must one with the wrong owner.
//! - After anything the program accepts on an honest curve, the curve's SOL covers the reserve and the fees,
//!   and its token account holds every token its state says it holds.
//! - The program never dies on a bad memory access. Its one way to die is a corrupted bump, which no longer
//!   gives a valid address to sign with.
//!
//! Corrupted curves and a mint that changes owner are states nothing can reach on chain. They look for bad
//! memory accesses only.

use {
    crate::{u64_at, Lcg, CURVE_RENT},
    litesvm::LiteSVM,
    solana_account::ReadableAccount,
    solana_address::Address,
    solana_instruction::Instruction,
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::collections::{BTreeMap, BTreeSet},
};

const MUST_REFUSE: [&str; 8] = [
    "short data",
    "no signature",
    "missing accounts",
    "repeated account",
    "swapped accounts",
    "unknown account",
    "wrong size account",
    "wrong owner",
];
/// The instruction unchanged, to show that the attacks start from ones that work.
const UNBROKEN: &str = "unbroken";
const EXTREMES: [u64; 10] = [0, 1, 2, 9999, 10000, 1 << 32, (1 << 63) - 1, 1 << 63, u64::MAX - 1, u64::MAX];
const SIZES: [usize; 23] =
    [0, 1, 2, 7, 8, 31, 32, 33, 63, 64, 71, 72, 81, 82, 83, 164, 165, 166, 223, 224, 225, 232, 1000];

/// How many inputs of each kind were sent and accepted, by instruction.
#[derive(Default)]
pub struct Tally(BTreeMap<(&'static str, &'static str), (u64, u64)>);

impl Tally {
    pub fn report(&self) {
        let (mut broken, mut accepted) = (0, 0);
        for ((name, kind), (sent, ok)) in &self.0 {
            println!("  {name:<8} {kind:<20} {sent:>7} sent {ok:>7} accepted");
            if *kind == UNBROKEN {
                assert!(*ok > 0, "{name}: the unbroken instruction never works, so attacking it shows nothing");
            } else {
                broken += sent;
                accepted += ok;
            }
        }
        println!("[PASS] attacks | {broken} broken inputs, {} refused | nothing forbidden accepted, every honest curve solvent, no bad memory access", broken - accepted);
    }
}

pub struct Target<'a> {
    pub svm: &'a LiteSVM,
    pub payer: &'a Keypair,
    pub curve: Address,
    pub curve_ata: Address,
}

impl Target<'_> {
    fn send(&self, svm: &LiteSVM, name: &'static str, kind: &'static str, ix: Instruction, who: &Keypair, honest: bool, tally: &mut Tally) {
        // Only the payer and `who` can sign
        if ix.accounts.iter().any(|a| a.is_signer && a.pubkey != who.pubkey() && a.pubkey != self.payer.pubkey()) {
            return;
        }
        let mut signers = vec![self.payer];
        if ix.accounts.iter().any(|a| a.is_signer && a.pubkey == who.pubkey()) {
            signers.push(who);
        }
        let msg = Message::new(&[ix], Some(&self.payer.pubkey()));
        let result = svm.simulate_transaction(Transaction::new(&signers, msg, svm.latest_blockhash()));
        let count = tally.0.entry((name, kind)).or_default();
        count.0 += 1;
        match result {
            Ok(info) => {
                count.1 += 1;
                assert!(!MUST_REFUSE.contains(&kind), "{name}: accepted with {kind}: {:?}", info.meta.logs);
                let after = |key: Address| info.post_accounts.iter().find(|a| a.0 == key).map(|a| &a.1);
                if let (true, Some(curve)) = (honest, after(self.curve)) {
                    let d = curve.data();
                    assert!(curve.lamports() >= CURVE_RENT + u64_at(d, 88) + u64_at(d, 128), "{name}, {kind}: the curve cannot pay what it owes");
                    if let Some(tokens) = after(self.curve_ata) {
                        // supply + pool - sold - burned
                        let held = u64_at(d, 104) as u128 + u64_at(d, 208) as u128 - u64_at(d, 96) as u128 - u64_at(d, 216) as u128;
                        assert!(u64_at(tokens.data(), 64) as u128 >= held, "{name}, {kind}: fewer tokens than the state says");
                    }
                }
            }
            Err(e) => {
                let died = format!("{:?}", e.err).contains("ProgramFailedToComplete");
                let bad_bump = e.meta.logs.iter().any(|l| l.contains("Could not create program address"));
                assert!(!died || bad_bump, "{name}, {kind}: the program died: {:?}", e.meta.logs);
            }
        }
    }

    pub fn attack(&self, bases: &[(&'static str, Instruction, Keypair)], rng: &mut Lcg, tally: &mut Tally) {
        let real = self.svm;
        for (name, ix, who) in bases {
            let mut try_ix = |kind: &'static str, change: &mut dyn FnMut(&mut Instruction)| {
                let mut x = ix.clone();
                change(&mut x);
                self.send(real, name, kind, x, who, true, tally);
            };

            // The instruction's data
            let len = ix.data.len();
            try_ix(UNBROKEN, &mut |_| ());
            for n in 0..len {
                try_ix("short data", &mut |x| x.data.truncate(n));
            }
            for n in [1, 7, 64] {
                try_ix("long data", &mut |x| x.data.extend(vec![0xAB; n]));
            }
            for op in (0..=255u8).filter(|op| *op != ix.data[0]) {
                try_ix("other opcode", &mut |x| x.data[0] = op);
            }
            // A launch has its bump before its numbers
            for off in (if len > 40 { 2 } else { 1 }..len).step_by(8).filter(|off| off + 8 <= len) {
                for v in EXTREMES {
                    try_ix("extreme number", &mut |x| x.data[off..off + 8].copy_from_slice(&v.to_le_bytes()));
                }
            }
            for _ in 0..60 {
                try_ix("random bytes", &mut |x| {
                    for _ in 0..1 + rng.below(3) {
                        let i = rng.below(len as u64) as usize;
                        x.data[i] = rng.next() as u8;
                    }
                });
            }

            // Which accounts it names
            let unknown = Address::new_unique();
            let n = ix.accounts.len();
            for i in 0..n {
                try_ix("missing accounts", &mut |x| x.accounts.truncate(i));
                try_ix("unknown account", &mut |x| {
                    x.accounts[i].pubkey = unknown;
                    x.accounts[i].is_signer = false;
                });
                if ix.accounts[i].is_signer {
                    try_ix("no signature", &mut |x| x.accounts[i].is_signer = false);
                }
                if ix.accounts[i].is_writable {
                    try_ix("read-only account", &mut |x| x.accounts[i].is_writable = false);
                }
                for j in (0..n).filter(|j| *j != i) {
                    try_ix("repeated account", &mut |x| {
                        x.accounts[i].pubkey = ix.accounts[j].pubkey;
                        x.accounts[i].is_signer &= ix.accounts[j].is_signer;
                    });
                    try_ix("swapped accounts", &mut |x| x.accounts.swap(i, j));
                }
            }

            // What the accounts hold
            let mut svm = real.clone();
            for key in ix.accounts.iter().map(|a| a.pubkey).collect::<BTreeSet<_>>() {
                let Some(before) = real.get_account(&key) else { continue };
                if before.executable || before.data.is_empty() {
                    continue;
                }
                for size in SIZES.into_iter().filter(|s| *s != before.data.len()) {
                    let mut acc = before.clone();
                    acc.data.resize(size, 1);
                    acc.lamports = acc.lamports.max(100_000_000);
                    svm.set_account(key, acc).unwrap();
                    self.send(&svm, name, "wrong size account", ix.clone(), who, false, tally);
                }
                // A trade does not check the mint's owner again: the launch did, and the curve names that mint for good
                let is_mint = before.data.len() == 82;
                let mut acc = before.clone();
                acc.owner = unknown;
                svm.set_account(key, acc).unwrap();
                self.send(&svm, name, if is_mint && *name != "launch" { "wrong mint owner" } else { "wrong owner" }, ix.clone(), who, false, tally);
                for round in 0..if key == self.curve { 240 } else { 0 } {
                    let mut acc = before.clone();
                    acc.lamports = 1 << 50;
                    for _ in 0..1 + rng.below(3) {
                        let off = 72 + 8 * rng.below(19) as usize;
                        let v = if round % 2 == 0 { EXTREMES[rng.below(10) as usize] } else { ((rng.next() << 33) ^ rng.next()) >> rng.below(64) };
                        acc.data[off..off + 8].copy_from_slice(&v.to_le_bytes());
                    }
                    if round % 5 == 0 {
                        acc.data[rng.below(8) as usize] = rng.next() as u8;
                    }
                    svm.set_account(key, acc).unwrap();
                    self.send(&svm, name, "corrupted curve", ix.clone(), who, false, tally);
                }
                svm.set_account(key, before).unwrap();
            }
        }
    }
}
