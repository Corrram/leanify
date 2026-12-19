import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfEmbeddedRootsAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfEmbeddedRootsAssembly/article.tex --lean tests/GapImagesOfEmbeddedRootsAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfEmbeddedRootsAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfEmbeddedRootsAssembly "article.tex" "fnv1a64:f2eedf9dfdfd0b47" with GapImagesOfEmbeddedRootsAssembly.vocabulary
