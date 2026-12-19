import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGeneratorComparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGeneratorComparison/article.tex --lean tests/GapImagesOfGeneratorComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGeneratorComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGeneratorComparison "article.tex" "fnv1a64:666b57981e9d1e5e" with GapImagesOfGeneratorComparison.vocabulary
