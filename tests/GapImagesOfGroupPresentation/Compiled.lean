import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGroupPresentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGroupPresentation/article.tex --lean tests/GapImagesOfGroupPresentation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGroupPresentation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGroupPresentation "article.tex" "fnv1a64:d23fd134e397063b" with GapImagesOfGroupPresentation.vocabulary
