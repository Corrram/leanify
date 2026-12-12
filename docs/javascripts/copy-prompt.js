// The line for an agent on the start page: its button copies it.
document.addEventListener('click', async event => {
  const button = event.target.closest('.pr-prompt button');
  if (!button) return;
  const code = button.parentElement.querySelector('code');
  const label = button.dataset.label ??= button.textContent;
  try {
    await navigator.clipboard.writeText(code.textContent.trim());
    button.textContent = 'Copied';
  } catch {
    // no clipboard (an old browser, a page not served over https): select the line instead
    const range = document.createRange();
    range.selectNodeContents(code);
    const selection = getSelection();
    selection.removeAllRanges();
    selection.addRange(range);
    button.textContent = 'Selected: now copy';
  }
  clearTimeout(button.timer);
  button.timer = setTimeout(() => { button.textContent = label; }, 1800);
});
