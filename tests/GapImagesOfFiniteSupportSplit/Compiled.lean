import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfFiniteSupportSplit.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfFiniteSupportSplit/article.tex --lean tests/GapImagesOfFiniteSupportSplit/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfFiniteSupportSplit.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfFiniteSupportSplit "article.tex" "fnv1a64:f75ac56a94d79812" with GapImagesOfFiniteSupportSplit.vocabulary
