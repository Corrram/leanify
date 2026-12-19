import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposing a cocone across an adjunction and back.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransposedCoconeRecoveryValues/article.tex --lean tests/GapTransposedCoconeRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransposedCoconeRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransposedCoconeRecoveryValues "article.tex" "fnv1a64:5bd46dcf9fd208d5" with GapTransposedCoconeRecoveryValues.vocabulary
