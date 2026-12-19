import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Binary unions and intersections of sieves.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinarySieveLatticeValues/article.tex --lean tests/GapBinarySieveLatticeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinarySieveLatticeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinarySieveLatticeValues "article.tex" "fnv1a64:3310608386798653" with GapBinarySieveLatticeValues.vocabulary
