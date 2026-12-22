import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCokernelLiftAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCokernelLiftAssembly/article.tex --lean tests/GapImagesOfCokernelLiftAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCokernelLiftAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCokernelLiftAssembly "article.tex" "fnv1a64:fd9265bdb4181a89" with GapImagesOfCokernelLiftAssembly.vocabulary
