import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Natural and integral unitizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegralUnitizationInputs/article.tex --lean tests/GapIntegralUnitizationInputs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegralUnitizationInputs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegralUnitizationInputs "article.tex" "fnv1a64:3e941dfa8a1be6cc" with GapIntegralUnitizationInputs.vocabulary
