import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Legs of the tautological cocone of ordinary representables.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrdinaryYonedaCoconeLegs/article.tex --lean tests/GapOrdinaryYonedaCoconeLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrdinaryYonedaCoconeLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrdinaryYonedaCoconeLegs "article.tex" "fnv1a64:e32ea60851d0927d" with GapOrdinaryYonedaCoconeLegs.vocabulary
