import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCoalgebraAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCoalgebraAssembly/article.tex --lean tests/GapImagesOfCoalgebraAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCoalgebraAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCoalgebraAssembly "article.tex" "fnv1a64:14e64438aea77328" with GapImagesOfCoalgebraAssembly.vocabulary
