import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfScalarRestriction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfScalarRestriction/article.tex --lean tests/GapImagesOfScalarRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfScalarRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfScalarRestriction "article.tex" "fnv1a64:b213ef00dab27062" with GapImagesOfScalarRestriction.vocabulary
