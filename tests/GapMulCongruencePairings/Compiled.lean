import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent along product congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulCongruencePairings/article.tex --lean tests/GapMulCongruencePairings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulCongruencePairings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulCongruencePairings "article.tex" "fnv1a64:5807345304db1c21" with GapMulCongruencePairings.vocabulary
