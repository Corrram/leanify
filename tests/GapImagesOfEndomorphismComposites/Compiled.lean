import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfEndomorphismComposites.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfEndomorphismComposites/article.tex --lean tests/GapImagesOfEndomorphismComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfEndomorphismComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfEndomorphismComposites "article.tex" "fnv1a64:45faf9e590d7ce30" with GapImagesOfEndomorphismComposites.vocabulary
