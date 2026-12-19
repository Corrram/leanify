import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fixed maps between representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapInvariantRepresentationMorphisms/article.tex --lean tests/GapInvariantRepresentationMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInvariantRepresentationMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInvariantRepresentationMorphisms "article.tex" "fnv1a64:40f7b01362026765" with GapInvariantRepresentationMorphisms.vocabulary
