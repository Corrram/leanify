import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products of finitely supported representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorRepresentationCoordinates/article.tex --lean tests/GapTensorRepresentationCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorRepresentationCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorRepresentationCoordinates "article.tex" "fnv1a64:cf46c0872fe4cca4" with GapTensorRepresentationCoordinates.vocabulary
