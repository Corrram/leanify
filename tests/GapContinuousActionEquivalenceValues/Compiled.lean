import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced equivalence on continuous actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousActionEquivalenceValues/article.tex --lean tests/GapContinuousActionEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousActionEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousActionEquivalenceValues "article.tex" "fnv1a64:df94385a3088aec7" with GapContinuousActionEquivalenceValues.vocabulary
