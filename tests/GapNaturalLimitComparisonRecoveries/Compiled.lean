import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The limit isomorphism of naturally isomorphic diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapNaturalLimitComparisonRecoveries/article.tex --lean tests/GapNaturalLimitComparisonRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNaturalLimitComparisonRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNaturalLimitComparisonRecoveries "article.tex" "fnv1a64:5214fded1b972298" with GapNaturalLimitComparisonRecoveries.vocabulary
