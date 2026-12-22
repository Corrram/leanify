import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposing a cone across an adjunction and back.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransposedConeRecoveryValues/article.tex --lean tests/GapTransposedConeRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransposedConeRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransposedConeRecoveryValues "article.tex" "fnv1a64:25fa26332c4df5b7" with GapTransposedConeRecoveryValues.vocabulary
