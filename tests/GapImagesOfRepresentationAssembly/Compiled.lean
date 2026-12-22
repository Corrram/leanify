import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfRepresentationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfRepresentationAssembly/article.tex --lean tests/GapImagesOfRepresentationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfRepresentationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfRepresentationAssembly "article.tex" "fnv1a64:77492e1fd3c24b0c" with GapImagesOfRepresentationAssembly.vocabulary
