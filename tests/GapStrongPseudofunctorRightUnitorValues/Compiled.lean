import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strong transformation right unitor.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongPseudofunctorRightUnitorValues/article.tex --lean tests/GapStrongPseudofunctorRightUnitorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongPseudofunctorRightUnitorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongPseudofunctorRightUnitorValues "article.tex" "fnv1a64:2edd9f43d74e31d4" with GapStrongPseudofunctorRightUnitorValues.vocabulary
