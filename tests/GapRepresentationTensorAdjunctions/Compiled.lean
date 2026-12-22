import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor hom adjunction for representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationTensorAdjunctions/article.tex --lean tests/GapRepresentationTensorAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationTensorAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationTensorAdjunctions "article.tex" "fnv1a64:015ea9917dc1b0a6" with GapRepresentationTensorAdjunctions.vocabulary
