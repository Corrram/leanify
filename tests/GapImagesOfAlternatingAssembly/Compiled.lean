import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAlternatingAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAlternatingAssembly/article.tex --lean tests/GapImagesOfAlternatingAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAlternatingAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAlternatingAssembly "article.tex" "fnv1a64:36f8392e1341980f" with GapImagesOfAlternatingAssembly.vocabulary
