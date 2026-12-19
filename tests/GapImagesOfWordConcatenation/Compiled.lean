import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfWordConcatenation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfWordConcatenation/article.tex --lean tests/GapImagesOfWordConcatenation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfWordConcatenation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfWordConcatenation "article.tex" "fnv1a64:555c224071c3c88b" with GapImagesOfWordConcatenation.vocabulary
