import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfShear.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfShear/article.tex --lean tests/GapImagesOfShear/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfShear.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfShear "article.tex" "fnv1a64:432576d3e249a4f8" with GapImagesOfShear.vocabulary
