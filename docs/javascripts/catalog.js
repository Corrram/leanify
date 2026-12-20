// No dictionary requests on ordinary documentation pages.
(() => {
  function redirect() {
    const target = document.getElementById(location.hash.slice(1));
    if (target?.matches('a[data-moved]')) location.replace(target.href);
  }
  redirect();
  addEventListener('hashchange', redirect);

  // Page long tables in place. Without JavaScript the full reference stays available.
  if (document.querySelector('[data-guide]')) {
    for (const table of document.querySelectorAll('article table')) {
      const rows = [...table.querySelectorAll('tbody tr')];
      if (rows.length <= 8) continue;
      const tools = document.createElement('div');
      tools.className = 'field-tools guide-filter';
      const label = document.createElement('label');
      label.textContent = 'Filter these ' + rows.length + ' examples';
      const input = document.createElement('input');
      input.type = 'search';
      input.placeholder = 'Word or symbol';
      const toggle = document.createElement('button');
      toggle.type = 'button';
      label.append(input);
      tools.append(label, toggle);
      (table.closest('.md-typeset__scrollwrap') || table).before(tools);
      let expanded = false;
      function update() {
        const q = input.value.toLowerCase().trim();
        let hits = 0;
        for (const row of rows) {
          const match = row.textContent.toLowerCase().includes(q);
          row.hidden = !match || (++hits > 4 && !expanded);
        }
        toggle.textContent = hits <= 4 ? hits + ' matches' : expanded ? 'Show fewer' : 'Show all ' + hits;
        toggle.disabled = hits <= 4;
      }
      input.oninput = () => { expanded = false; update(); };
      toggle.onclick = () => { expanded = !expanded; update(); };
      update();
    }
  }

  const tools = document.querySelector('[data-fields]');
  if (tools) {
    const input = tools.querySelector('input'), select = tools.querySelector('select');
    let subject = 'Core';
    const rows = [...document.querySelectorAll('article tbody tr')].filter(row => {
      if (row.querySelector('strong') && !row.querySelector('a')) {
        subject = row.querySelector('strong').textContent;
        row.hidden = true;
        return false;
      }
      row.dataset.subject = subject;
      return true;
    });
    for (const name of new Set(rows.map(r => r.dataset.subject))) select.add(new Option(name, name));
    const more = document.createElement('button');
    more.type = 'button';
    more.textContent = 'More fields';
    more.className = 'fields-next';
    document.querySelector('article .md-typeset__scrollwrap, article table').after(more);
    let limit = 12;
    function filter() {
      const term = input.value.toLowerCase().trim();
      let count = 0;
      for (const row of rows) {
        row.hidden = Boolean(select.value && row.dataset.subject !== select.value) ||
          !row.textContent.toLowerCase().includes(term);
        if (!row.hidden && ++count > limit) row.hidden = true;
      }
      more.hidden = limit >= count;
      tools.querySelector('[role=status]').textContent = Math.min(count, limit) + ' of ' + count + (count === 1 ? ' field' : ' fields');
    }
    input.oninput = select.onchange = () => { limit = 12; filter(); };
    more.onclick = () => { limit += 12; filter(); };
    filter();
  }

  const root = document.querySelector('[data-catalog]');
  const study = document.querySelector('[data-case]');
  if (!root && !study) return;
  const ref = document.createElement('link');
  ref.rel = 'stylesheet';
  ref.href = '../demo/note/katex/katex.min.css';
  document.head.append(ref);
  const katex = document.createElement('script');
  katex.src = '../glossary/katex.min.js';
  const loaded = new Promise(resolve => { katex.onload = katex.onerror = () => resolve(); });
  document.head.append(katex);

  if (study) {
    loaded.then(() => {
      if (!window.katex) return;
      for (const code of document.querySelectorAll('.tabbed-block .highlight')) {
        const source = code.textContent;
        if (!source.includes('\\(')) continue;
        const passage = document.createElement('div');
        passage.className = 'case-passage';
        const math = /\\\(([\s\S]*?)\\\)|\\\[([\s\S]*?)\\\]/g;
        let pos = 0;
        try {
          for (const m of source.matchAll(math)) {
            passage.append(source.slice(pos, m.index));
            const part = document.createElement('span');
            window.katex.render(m[1] ?? m[2], part, {displayMode: m[2] !== undefined,
              macros: {'\\R':'\\mathbb{R}', '\\Prob':'\\mathbb{P}', '\\E':'\\mathbb{E}', '\\de':'\\,\\mathrm{d}'},
              trust: false, strict: 'ignore'});
            passage.append(part);
            pos = m.index + m[0].length;
          }
        } catch { continue; } // Retain the source if a formula cannot be rendered.
        passage.append(source.slice(pos));
        const raw = document.createElement('details');
        const summary = document.createElement('summary');
        summary.textContent = 'Show LaTeX';
        code.replaceWith(passage, raw);
        raw.append(summary, code);
      }
    });
    return;
  }
  const form = root.querySelector('form'), {field, query} = form.elements;
  const list = root.querySelector('.entries'), status = root.querySelector('[role=status]');
  const more = root.querySelector('.more');
  const label = name => ({examples: 'Worked examples', bundles: 'Bundles'}[name] || name);
  const el = (tag, text) => Object.assign(document.createElement(tag), {textContent: text});
  // The catalogue is plain text. Only delimited mathematics goes through KaTeX.
  function rich(node, value) {
    for (const part of value.split(/(\$[^$\n]+\$|`[^`]+`)/g)) {
      if (part.startsWith('$') && part.endsWith('$') && part.length > 1 && window.katex) {
        const math = el('span', '');
        try {
          window.katex.render(part.slice(1, -1), math, {trust: false, strict: 'ignore', maxSize: 10});
          node.append(math);
          continue;
        } catch { /* Keep unsupported notation legible as source. */ }
      }
      node.append(part.startsWith('`') && part.endsWith('`') ? el('code', part.slice(1, -1)) : part);
    }
    return node;
  }
  function card([name, kind, phrase, ...values], number, expanded) {
    const box = el('section', '');
    const link = el('a', 'Link to entry');
    link.href = location.pathname + '#' + name + '/' + number;
    const top = el('div', label(name) + ' · ' + kind + '  ');
    top.append(link);
    const details = el('details', '');
    details.open = expanded;
    details.append(el('summary', 'Reading and Lean meaning'));
    for (const value of values) details.append(rich(el('p', ''), value));
    box.append(top, rich(el('p', ''), phrase.replaceAll('`','')), details);
    list.append(box);
  }

  async function get(name, signal) {
    const response = await fetch('data/' + name + '.json', {signal});
    if (!response.ok) throw new Error('Missing dictionary data');
    return response.json();
  }
  let controller;
  function failed(error) {
    if (error.name !== 'AbortError') status.textContent = 'Could not load the dictionary. Reload the page or download the vocabulary below.';
  }
  async function start() {
    const {fields, size} = await get('index');
    for (const name of Object.keys(fields).sort()) field.add(new Option(label(name), name));
    await loaded;
    async function search() {
      controller?.abort();
      controller = new AbortController();
      const {signal} = controller;
      const [name, id] = location.hash.slice(1).split('/');
      field.value = Object.hasOwn(fields, name) ? name : '';
      query.value = new URLSearchParams(location.search).get('term') || '';
      const q = query.value.toLowerCase().trim();
      const one = field.value && /^[1-9]\d*$/.test(id || '');
      list.replaceChildren();
      more.hidden = true;
      status.textContent = 'Searching…';
      const range = fields[field.value] || {start: 0, count: Object.values(fields).reduce((n, r) => n + r.count, 0)};
      let cursor = range.start + (one ? Number(id) - 1 : 0);
      const end = Math.min(range.start + range.count, one ? cursor + 1 : Infinity);
      // A rare fragment (e.g. 'ix.r' in Matrix.rank) skips most of the large field.
      const grams = [...q.matchAll(/(?=([a-z][a-z._]{3}))/g)].map(m => m[1]);
      const gram = grams.find(g => /[._]/.test(g)) || grams[0];
      const candidates = gram && range.count > size ? new Set((await get(gram[0], signal))[gram] || []) : null;
      if (signal.aborted) return;
      let saved, block = -1;
      async function page() {
        more.hidden = true;
        const initial = list.childElementCount;
        status.textContent = 'Searching…';
        while (cursor < end && list.childElementCount < initial + 15) {
          const index = Math.floor(cursor / size);
          if (candidates && !candidates.has(index)) {
            cursor = (index + 1) * size;
            continue;
          }
          if (block !== index) {
            saved = await get(index, signal);
            if (signal.aborted) return;
            block = index;
          }
          const row = saved[cursor % size];
          if (!q || row.join(' ').toLowerCase().includes(q)) {
            card(row, cursor - fields[row[0]].start + 1, Boolean(one));
          }
          cursor++;
        }
        const count = list.childElementCount;
        status.textContent = count ? count.toLocaleString() + ' shown' + (q || one ? '' : ' of ' + range.count.toLocaleString()) :
          'No entries found. Try a shorter phrase or another field.';
        more.hidden = cursor >= end;
        if (initial && count > initial) list.children[initial].querySelector('a').focus();
      }
      more.onclick = () => page().catch(failed);
      await page();
    }
    function submit(event) {
      event.preventDefault();
      const url = new URL(location.href);
      url.hash = field.value;
      url.search = '';
      if (query.value.trim()) url.searchParams.set('term', query.value.trim());
      history.pushState(null, '', url);
      search().catch(failed);
    }
    form.onsubmit = field.onchange = submit;
    list.addEventListener('click', event => {
      const link = event.target.closest('a');
      if (!link || event.ctrlKey || event.metaKey || event.shiftKey) return;
      event.preventDefault();
      history.pushState(null, '', location.pathname + link.hash);
      search().catch(failed);
      root.scrollIntoView();
    });
    addEventListener('popstate', () => search().catch(failed));
    await search();
  }
  start().catch(failed);
})();
