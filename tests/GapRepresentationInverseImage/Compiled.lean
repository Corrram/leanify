import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse correspondence for a representation.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationInverseImage/article.tex --lean tests/GapRepresentationInverseImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationInverseImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationInverseImage "article.tex" "fnv1a64:0f36d69be3bcf6db" with GapRepresentationInverseImage.vocabulary
