import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Regular wreath products.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularWreathCoordinates/article.tex --lean tests/GapRegularWreathCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularWreathCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularWreathCoordinates "article.tex" "fnv1a64:5f83a0cd91e8a0b6" with GapRegularWreathCoordinates.vocabulary
