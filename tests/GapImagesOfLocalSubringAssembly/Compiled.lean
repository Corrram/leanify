import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLocalSubringAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLocalSubringAssembly/article.tex --lean tests/GapImagesOfLocalSubringAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLocalSubringAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLocalSubringAssembly "article.tex" "fnv1a64:d34a56d10e11ad7d" with GapImagesOfLocalSubringAssembly.vocabulary
