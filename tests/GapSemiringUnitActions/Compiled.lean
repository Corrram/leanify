import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Semiring units as automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemiringUnitActions/article.tex --lean tests/GapSemiringUnitActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemiringUnitActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemiringUnitActions "article.tex" "fnv1a64:d0e4ebac5aed8f67" with GapSemiringUnitActions.vocabulary
