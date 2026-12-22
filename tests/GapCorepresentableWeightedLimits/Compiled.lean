import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weighted limits for corepresentable weights.
Regenerate the pin with

    lake exe leanify prepare tests/GapCorepresentableWeightedLimits/article.tex --lean tests/GapCorepresentableWeightedLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCorepresentableWeightedLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCorepresentableWeightedLimits "article.tex" "fnv1a64:0d0ffd3e7eef53a6" with GapCorepresentableWeightedLimits.vocabulary
