import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSheafGenerationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSheafGenerationAssembly/article.tex --lean tests/GapImagesOfSheafGenerationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSheafGenerationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSheafGenerationAssembly "article.tex" "fnv1a64:57079257849c5064" with GapImagesOfSheafGenerationAssembly.vocabulary
