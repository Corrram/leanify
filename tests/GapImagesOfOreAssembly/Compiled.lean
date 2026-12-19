import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfOreAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfOreAssembly/article.tex --lean tests/GapImagesOfOreAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfOreAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfOreAssembly "article.tex" "fnv1a64:a78d712efb8478ed" with GapImagesOfOreAssembly.vocabulary
