import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Internal additive group homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveGroupArrowReconstructions/article.tex --lean tests/GapAdditiveGroupArrowReconstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveGroupArrowReconstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveGroupArrowReconstructions "article.tex" "fnv1a64:71479a8328bd9e74" with GapAdditiveGroupArrowReconstructions.vocabulary
