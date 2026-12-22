import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfModuleActionConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfModuleActionConstruction/article.tex --lean tests/GapImagesOfModuleActionConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfModuleActionConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfModuleActionConstruction "article.tex" "fnv1a64:3c1eef5eaa4182fc" with GapImagesOfModuleActionConstruction.vocabulary
