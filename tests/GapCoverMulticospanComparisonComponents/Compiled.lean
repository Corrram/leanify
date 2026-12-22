import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left component of the multicospan comparison under postcomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverMulticospanComparisonComponents/article.tex --lean tests/GapCoverMulticospanComparisonComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverMulticospanComparisonComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverMulticospanComparisonComponents "article.tex" "fnv1a64:db7aa93a04604b8a" with GapCoverMulticospanComparisonComponents.vocabulary
