import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfShortSplittingAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfShortSplittingAssembly/article.tex --lean tests/GapImagesOfShortSplittingAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfShortSplittingAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfShortSplittingAssembly "article.tex" "fnv1a64:a95b6f838b663c2d" with GapImagesOfShortSplittingAssembly.vocabulary
