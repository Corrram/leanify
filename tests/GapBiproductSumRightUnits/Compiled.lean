import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Right neutrality of zero for addition through a binary biproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductSumRightUnits/article.tex --lean tests/GapBiproductSumRightUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductSumRightUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductSumRightUnits "article.tex" "fnv1a64:d1334fd0c15fd3d6" with GapBiproductSumRightUnits.vocabulary
