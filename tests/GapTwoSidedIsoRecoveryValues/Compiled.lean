import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under a change of both endpoints of an isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoSidedIsoRecoveryValues/article.tex --lean tests/GapTwoSidedIsoRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoSidedIsoRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoSidedIsoRecoveryValues "article.tex" "fnv1a64:84cce5055bf07dbd" with GapTwoSidedIsoRecoveryValues.vocabulary
