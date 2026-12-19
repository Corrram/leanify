import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the value monoid of an additive valuation.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveValuationMaps/article.tex --lean tests/GapAdditiveValuationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveValuationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveValuationMaps "article.tex" "fnv1a64:1e0b6ebf04cfc0f7" with GapAdditiveValuationMaps.vocabulary
