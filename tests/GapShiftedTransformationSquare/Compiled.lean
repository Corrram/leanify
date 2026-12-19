import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality in one degree of a morphism between families of shifted functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftedTransformationSquare/article.tex --lean tests/GapShiftedTransformationSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftedTransformationSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftedTransformationSquare "article.tex" "fnv1a64:d94324e0f7704d8d" with GapShiftedTransformationSquare.vocabulary
