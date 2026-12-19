import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAdditiveOreAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAdditiveOreAssembly/article.tex --lean tests/GapImagesOfAdditiveOreAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAdditiveOreAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAdditiveOreAssembly "article.tex" "fnv1a64:684420a7e5dc1f05" with GapImagesOfAdditiveOreAssembly.vocabulary
