import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNonUnitalAlgHomSplitting.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNonUnitalAlgHomSplitting/article.tex --lean tests/GapImagesOfNonUnitalAlgHomSplitting/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNonUnitalAlgHomSplitting.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNonUnitalAlgHomSplitting "article.tex" "fnv1a64:4d404c29a6bf669d" with GapImagesOfNonUnitalAlgHomSplitting.vocabulary
