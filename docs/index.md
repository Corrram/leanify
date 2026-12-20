---
hide:
  - navigation
  - toc
---

<div class="pr-hero" markdown>

# Leanify

<p class="pr-tag">Check your mathematics directly from LaTeX.</p>

Leanify reads the statements in your paper, flags unclear wording and turns
the claims it understands into Lean statements. You or an AI agent supply
the proofs. Lean checks them.

[Get started](quickstart.md){ .md-button .md-button--primary }
[Explore an example](demo.md){ .md-button }
[Use an AI agent](ai.md){ .md-button }

</div>

## Three steps

<div class="grid cards" markdown>

-   **1 · Compile**

    Add `\usepackage{leanify}` and run the checker. See warnings at the lines that need attention.

-   **2 · Clarify**

    State a missing convention or correct a typo. Compare the formal reading with what you meant.

-   **3 · Verify**

    Prove the generated statements. The certificate records which results hold and which printed proofs were checked step by step.

</div>

## Can you spot the mistake?

<div class="pr-example" markdown>

For every positive real number *x*,

<div class="pr-formula" aria-label="x plus one over x is greater than two">x + 1/x &gt; 2</div>

<details><summary>Show the counterexample</summary>
<p>At <strong>x = 1</strong>, the left side equals 2. Changing &gt; to ≥ changes the claim. The author must approve that correction.</p>
</details>

[Inspect the false theorem](demo/refuted/index.html) · [See the correction](demo/note/changes.html#review-6) · [Read the verified note](demo/note/index.html)

</div>

## Research articles

<!-- paper-reports -->

[See what changed in a research paper](case-study.md) · [Browse all three examples](research.md)

## What can I check today?

You can check a draft for ambiguous notation and missing definitions before learning Lean.
A sentence the grammar cannot read remains unchecked. Existing papers can require substantial
editing, and a verified result can still have an unchecked printed proof.

[Capabilities and limitations](capabilities.md) · [How verification works](pipeline.md) · [Instructions for agents](agents.md)
