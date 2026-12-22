import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The shift functor at a chosen index.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftStructureFunctorValues/article.tex --lean tests/GapShiftStructureFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftStructureFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftStructureFunctorValues "article.tex" "fnv1a64:bedcb12bfbbbc5eb" with GapShiftStructureFunctorValues.vocabulary
