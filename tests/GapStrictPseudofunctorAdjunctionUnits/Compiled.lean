import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of a transported bicategorical adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictPseudofunctorAdjunctionUnits/article.tex --lean tests/GapStrictPseudofunctorAdjunctionUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictPseudofunctorAdjunctionUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictPseudofunctorAdjunctionUnits "article.tex" "fnv1a64:b79602ee588a0fe7" with GapStrictPseudofunctorAdjunctionUnits.vocabulary
