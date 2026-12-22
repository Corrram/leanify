import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSemimoduleComposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSemimoduleComposition/article.tex --lean tests/GapImagesOfSemimoduleComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSemimoduleComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSemimoduleComposition "article.tex" "fnv1a64:d34af3888ab5b3f7" with GapImagesOfSemimoduleComposition.vocabulary
