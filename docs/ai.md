# Verify your article with AI

Use a coding agent that can read the project folder, edit LaTeX and run
commands locally. Start from a saved copy. Check your manuscript’s privacy
requirements before giving an external service access.

## Give the agent this prompt

<div class="pr-prompt">
<code>Follow https://corrram.github.io/leanify/agents/ for my article. Preserve the original, explain each edit and ask before changing any mathematical claim. Check the readings, attempt the proofs and hand back the HTML reader, comparison, certificate and remaining issues.</code>
<button type="button">Copy prompt</button>
</div>

If the folder contains several papers, include your main filename.

## What you decide

1. **Compile.** Check which results the agent could read. Decide what ambiguous symbols mean.
2. **Clarify.** Review [the highlighted changes](demo/note/changes.html#review-6). A counterexample calls for your decision before anyone changes a theorem.
3. **Verify.** Inspect the proof evidence. Ask the agent to list open claims, assumptions and any printed steps that Lean did not check.

## What you get back

Keep the original, revised LaTeX and a diff with reasons. Open
`article-reader/index.html` for the [interactive reader](demo/note/index.html)
and **Changes** for the comparison. Keep the whole folder together.
Deleted text, comments and explanations can be private.

The Lean project and certificate report let others check the results.
Some obligations may remain open. [Read the status labels](demo.md#the-markers)
or [open the full agent protocol](agents.md).
