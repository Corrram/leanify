import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (wave 3 of full Mathlib support, 2026-12-10) that the base type `[-\infty,\infty]` (Mathlib `EReal`) opens: its arithmetic, `\exp` and `\log` between `[-\infty,\infty]` and `[0,\infty]`, the abscissa of absolute convergence of an L-series, exponential and linear growth rates, topological entropy.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortKT4/article.tex --lean tests/GapSortKT4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortKT4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortKT4 "article.tex" "fnv1a64:ad6b14758ee313e9" with GapSortKT4.vocabulary
