import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAddSplitSequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAddSplitSequence/article.tex --lean tests/GapImagesOfAddSplitSequence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAddSplitSequence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAddSplitSequence "article.tex" "fnv1a64:0f41879932aae1d7" with GapImagesOfAddSplitSequence.vocabulary
