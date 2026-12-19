import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfFiniteModulePresentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfFiniteModulePresentation/article.tex --lean tests/GapImagesOfFiniteModulePresentation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfFiniteModulePresentation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfFiniteModulePresentation "article.tex" "fnv1a64:3836415332930e0e" with GapImagesOfFiniteModulePresentation.vocabulary
