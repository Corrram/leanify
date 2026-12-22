import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfReindexedComposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfReindexedComposition/article.tex --lean tests/GapImagesOfReindexedComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfReindexedComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfReindexedComposition "article.tex" "fnv1a64:db87a45723b495c7" with GapImagesOfReindexedComposition.vocabulary
