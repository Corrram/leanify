import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSplitSequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSplitSequence/article.tex --lean tests/GapImagesOfSplitSequence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSplitSequence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSplitSequence "article.tex" "fnv1a64:989910a8a8b7f2cb" with GapImagesOfSplitSequence.vocabulary
