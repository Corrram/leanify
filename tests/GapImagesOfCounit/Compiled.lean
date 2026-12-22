import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCounit.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCounit/article.tex --lean tests/GapImagesOfCounit/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCounit.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCounit "article.tex" "fnv1a64:cb69d65eb53d6ae6" with GapImagesOfCounit.vocabulary
