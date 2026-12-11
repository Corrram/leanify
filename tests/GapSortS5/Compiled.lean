import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations about lists, multisets, lists and multisets of natural numbers and formal power series (wave 3 of full Mathlib support, 2026-12-09): classes of the field `types` used as type constructors, as `polynomial` is (`a list of elements of $X$`, `a multiset of elements of $X$`, `a formal power series over $R$`).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortS5/article.tex --lean tests/GapSortS5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortS5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortS5 "article.tex" "fnv1a64:cf51d0bb5d1b0fa5" with GapSortS5.vocabulary
