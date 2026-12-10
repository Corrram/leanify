import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (wave 3 of full Mathlib support, 2026-12-10) that the base types `[0,\infty]` and `ℕ∞` and multivariate power series opened: maps in a Lebesgue space and Lebesgue norms, the sequence spaces, extended gauges, spectral radii, densities with values in `[0,\infty]`, Hölder norms, oscillations, separated sets, covering and packing numbers, Krull dimensions, lengths and support dimensions, extended orders of vanishing, generalized eigenspaces of an order in `ℕ∞`, maps of a differentiability class, substitution into a power series and weighted orders.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortKT1/article.tex --lean tests/GapSortKT1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortKT1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortKT1 "article.tex" "fnv1a64:5270572723789631" with GapSortKT1.vocabulary
