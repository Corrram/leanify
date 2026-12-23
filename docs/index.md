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

## From an informal statement to a checked theorem

<div class="pr-example" markdown>

A draft says:

```latex
We have $x+\frac1x\ge2$.
```

The author has positive numbers in mind, but the text does not say so. Leanify reports the line:

``` { .text .no-copy }
warning: x is not defined: sentence not checked
```

State the assumption:

```latex
Let $x$ be a positive real number. Then $x+\frac1x\ge2$.
```

Leanify now reads one precise claim, which you can compare with what you meant and prove in Lean:

``` { .text .no-copy }
∀ x ∈ ℝ with 0 < x, 2 ≤ x + 1/x
```

[Read the verified note](demo/note/index.html) · [See how a false claim is reported](demo/refuted/index.html) · [Work through the example](getting-started.md)

</div>

## Research articles

<!-- paper-reports -->

[See what changed in a research paper](case-study.md) · [Browse all three examples](research.md)

## What can I check today?

You can check a draft for ambiguous notation and missing definitions before learning Lean.
A sentence the grammar cannot read remains unchecked. Existing papers can require substantial
editing, and a verified result can still have an unchecked printed proof.

[Capabilities and limitations](capabilities.md) · [How verification works](pipeline.md) · [Instructions for agents](agents.md)
