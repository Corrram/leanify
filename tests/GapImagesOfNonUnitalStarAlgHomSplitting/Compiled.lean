import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNonUnitalStarAlgHomSplitting.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNonUnitalStarAlgHomSplitting/article.tex --lean tests/GapImagesOfNonUnitalStarAlgHomSplitting/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNonUnitalStarAlgHomSplitting.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNonUnitalStarAlgHomSplitting "article.tex" "fnv1a64:a7daea901dc4691d" with GapImagesOfNonUnitalStarAlgHomSplitting.vocabulary
