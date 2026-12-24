// LeanPad's only script. Everything else is HTML that Lean renders. This finds a Solana wallet through
// the Wallet Standard, asks the Lean server to prepare a transaction for it, and has the wallet sign
// exactly the transaction Lean approved. The server refuses any signed bytes that differ from it.
(() => {
  const wallets = [];
  const register = (...found) => { for (const w of found) if (!wallets.includes(w)) wallets.push(w); return () => {}; };
  window.addEventListener('wallet-standard:register-wallet', e => { try { e.detail({ register }); } catch {} });
  window.dispatchEvent(new CustomEvent('wallet-standard:app-ready', { detail: { register } }));

  let wallet = null, account = null;
  async function connect(chain) {
    if (account) return account;
    const w = wallets.find(w => w.features['standard:connect'] && w.features['solana:signTransaction'] && w.chains.includes(chain));
    if (!w) throw Error('Install or unlock a Solana wallet that supports transaction signing');
    const { accounts } = await w.features['standard:connect'].connect();
    const a = (accounts && accounts[0]) || w.accounts[0];
    if (!a) throw Error('The wallet did not share an account');
    wallet = w; account = a;
    return a;
  }

  async function post(url, fields) {
    const r = await fetch(url, { method: 'POST', headers: { 'content-type': 'application/x-www-form-urlencoded' },
      body: new URLSearchParams(fields) });
    const d = await r.json();
    if (!r.ok) throw Error(d.error || 'Request failed');
    return d;
  }

  async function sign(transaction, chain) {
    const bytes = Uint8Array.from(atob(transaction), c => c.charCodeAt(0));
    const [out] = await wallet.features['solana:signTransaction'].signTransaction({ account, transaction: bytes, chain });
    return btoa(Array.from(out.signedTransaction, b => String.fromCharCode(b)).join(''));
  }

  // A Jupiter buy on mainnet, from a token page.
  const form = document.querySelector('.trade-form');
  if (form) {
    const result = document.querySelector('[data-result]');
    const error = document.querySelector('[data-error]');
    const who = document.querySelector('[data-wallet]');
    const fail = message => { error.textContent = message; error.hidden = false; };
    let prepared = null;

    form.querySelector('[data-prepare]').addEventListener('click', async e => {
      const button = e.currentTarget;
      error.hidden = true; button.disabled = true;
      try {
        const a = await connect('solana:mainnet');
        who.textContent = `Wallet ${a.address.slice(0, 4)}…${a.address.slice(-4)}`;
        who.hidden = false;
        const f = new FormData(form);
        const d = await post('/api/trade/prepare', { mint: form.dataset.mint, wallet: a.address,
          amount: f.get('amount'), slippage: f.get('slippage'), fee: f.get('fee') });
        result.innerHTML = d.html; // rendered and escaped by Lean
        prepared = d.approved ? { id: d.id, transaction: d.transaction, at: Date.now() } : null;
      } catch (x) { fail(x.message); }
      finally { button.disabled = false; }
    });

    result.addEventListener('click', async e => {
      const button = e.target.closest('[data-sign]');
      if (!button || !prepared) return;
      error.hidden = true; button.disabled = true; button.textContent = 'Waiting for wallet';
      try {
        if (Date.now() - prepared.at > 30000) throw Error('Quote expired; prepare a new buy');
        const signed = await sign(prepared.transaction, 'solana:mainnet');
        const d = await post('/api/trade/execute', { id: prepared.id, signed });
        prepared = null;
        result.innerHTML = d.html;
      } catch (x) {
        fail(x.message);
        button.disabled = false; button.textContent = 'Sign and submit buy';
      }
    });
  }

  // LeanPad coins, on the network the page names: launch from the launch page; buy, sell, claim and migrate from a coin's page.
  for (const box of document.querySelectorAll('[data-coin]')) {
    const panel = box.querySelector('[data-coin-wallet]');
    const result = box.querySelector('[data-coin-result]');
    const error = box.querySelector('[data-coin-error]');
    const connectButton = box.querySelector('[data-coin-connect]');
    const fail = message => { error.textContent = message; error.hidden = false; };
    const net = box.dataset.net, chain = 'solana:' + net;
    let prepared = null;
    const refresh = async () => {
      panel.innerHTML = (await post('/api/coin/wallet', { wallet: account.address, curve: box.dataset.curve || '' })).html;
      connectButton.hidden = true;
    };

    box.addEventListener('click', async e => {
      const button = e.target.closest('[data-coin-connect], [data-coin-action], [data-coin-sign]');
      if (!button) return;
      error.hidden = true; button.disabled = true;
      try {
        if (button.matches('[data-coin-connect]')) {
          await connect(chain);
          await refresh();
        } else if (button.matches('[data-coin-action]')) {
          if (!account) { await connect(chain); await refresh(); }
          const f = Object.fromEntries(new FormData(button.closest('form') || undefined));
          const d = await post('/api/coin/prepare', { ...f, action: button.dataset.coinAction, wallet: account.address,
            curve: box.dataset.curve || '' });
          result.innerHTML = d.html; // rendered and escaped by Lean
          prepared = d.approved ? { id: d.id, transaction: d.transaction } : null;
        } else if (prepared) {
          button.textContent = 'Waiting for wallet';
          const signed = await sign(prepared.transaction, chain);
          button.textContent = 'Sending to ' + net;
          const d = await post('/api/coin/execute', { id: prepared.id, signed });
          prepared = null;
          result.innerHTML = d.html;
          await refresh();
        }
      } catch (x) { fail(x.message); }
      finally { button.disabled = false; }
    });
  }

  // BoundPerp on devnet, from the perps page.
  const perp = document.querySelector('[data-perp]');
  if (perp) {
    const panel = perp.querySelector('[data-perp-wallet]');
    const result = perp.querySelector('[data-perp-result]');
    const error = perp.querySelector('[data-perp-error]');
    const fail = message => { error.textContent = message; error.hidden = false; };
    let prepared = null;
    const refresh = async () => { panel.innerHTML = (await post('/api/perp/wallet', { wallet: account.address })).html; };

    perp.addEventListener('click', async e => {
      const button = e.target.closest('[data-perp-connect], [data-perp-action], [data-perp-sign]');
      if (!button) return;
      error.hidden = true; button.disabled = true;
      try {
        if (button.matches('[data-perp-connect]')) {
          await connect('solana:devnet');
          await refresh();
          button.hidden = true;
        } else if (button.matches('[data-perp-action]')) {
          const f = Object.fromEntries(new FormData(button.closest('form') || undefined));
          const d = await post('/api/perp/prepare', { ...f, action: button.dataset.perpAction, wallet: account.address,
            position: button.dataset.position || '', shares: button.dataset.shares || '' });
          result.innerHTML = d.html; // rendered and escaped by Lean
          prepared = d.approved ? { id: d.id, transaction: d.transaction } : null;
        } else if (prepared) {
          button.textContent = 'Waiting for wallet';
          const signed = await sign(prepared.transaction, 'solana:devnet');
          button.textContent = 'Sending to devnet';
          const d = await post('/api/perp/execute', { id: prepared.id, signed });
          prepared = null;
          result.innerHTML = d.html;
          await refresh();
        }
      } catch (x) { fail(x.message); }
      finally { button.disabled = false; }
    });
  }
})();
