import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of an adjunction mapped by a pseudofunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudofunctorAdjunctionUnitValues/article.tex --lean tests/GapPseudofunctorAdjunctionUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudofunctorAdjunctionUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudofunctorAdjunctionUnitValues "article.tex" "fnv1a64:b7db481eeaf5f7eb" with GapPseudofunctorAdjunctionUnitValues.vocabulary
