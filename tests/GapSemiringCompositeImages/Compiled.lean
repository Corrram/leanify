import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing homomorphisms of semirings and Boolean rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemiringCompositeImages/article.tex --lean tests/GapSemiringCompositeImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemiringCompositeImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemiringCompositeImages "article.tex" "fnv1a64:9d494de95870c870" with GapSemiringCompositeImages.vocabulary
