import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization for a commuting whiskered left lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalCommutingLeftLiftFactorizations/article.tex --lean tests/GapBicategoricalCommutingLeftLiftFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalCommutingLeftLiftFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalCommutingLeftLiftFactorizations "article.tex" "fnv1a64:96a0b0141550f550" with GapBicategoricalCommutingLeftLiftFactorizations.vocabulary
