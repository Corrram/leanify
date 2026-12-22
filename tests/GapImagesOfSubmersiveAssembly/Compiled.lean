import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSubmersiveAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSubmersiveAssembly/article.tex --lean tests/GapImagesOfSubmersiveAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSubmersiveAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSubmersiveAssembly "article.tex" "fnv1a64:7144fbfe3c417361" with GapImagesOfSubmersiveAssembly.vocabulary
