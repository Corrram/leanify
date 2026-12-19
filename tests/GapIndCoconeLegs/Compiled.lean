import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an ind presentation from a colimit cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndCoconeLegs/article.tex --lean tests/GapIndCoconeLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndCoconeLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndCoconeLegs "article.tex" "fnv1a64:698cf3974d972b46" with GapIndCoconeLegs.vocabulary
