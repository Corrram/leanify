import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two Yoneda comparisons on a slice agree at a representable.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentableSliceYonedaValues/article.tex --lean tests/GapRepresentableSliceYonedaValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentableSliceYonedaValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentableSliceYonedaValues "article.tex" "fnv1a64:9946b4d51380a349" with GapRepresentableSliceYonedaValues.vocabulary
