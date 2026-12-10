import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (wave 3 of full Mathlib support, 2026-12-10) that the base types `[0,\infty]` and `ℕ∞` and multivariate power series opened: maps in a Lebesgue space and Lebesgue norms, the sequence spaces, extended gauges, spectral radii, densities with values in `[0,\infty]`, Hölder norms, oscillations, separated sets, covering and packing numbers, Krull dimensions, lengths and support dimensions, extended orders of vanishing, generalized eigenspaces of an order in `ℕ∞`, maps of a differentiability class, substitution into a power series and weighted orders.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortKT3/article.tex --lean tests/GapSortKT3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortKT3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortKT3 "article.tex" "fnv1a64:2f1f731d6afdbd91" with GapSortKT3.vocabulary
