import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Contravariance of the sheaf fiber in a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafPointCompositeMaps/article.tex --lean tests/GapSheafPointCompositeMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafPointCompositeMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafPointCompositeMaps "article.tex" "fnv1a64:3f02576ef61790b3" with GapSheafPointCompositeMaps.vocabulary
