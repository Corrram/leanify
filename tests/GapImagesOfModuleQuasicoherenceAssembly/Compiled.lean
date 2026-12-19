import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfModuleQuasicoherenceAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfModuleQuasicoherenceAssembly/article.tex --lean tests/GapImagesOfModuleQuasicoherenceAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfModuleQuasicoherenceAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfModuleQuasicoherenceAssembly "article.tex" "fnv1a64:5bd9d449b1274fc7" with GapImagesOfModuleQuasicoherenceAssembly.vocabulary
