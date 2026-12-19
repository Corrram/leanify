import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery from the two arrow transfinite composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompositeTransfiniteRecoveryValues/article.tex --lean tests/GapCompositeTransfiniteRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompositeTransfiniteRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompositeTransfiniteRecoveryValues "article.tex" "fnv1a64:f8bd07057a40a249" with GapCompositeTransfiniteRecoveryValues.vocabulary
