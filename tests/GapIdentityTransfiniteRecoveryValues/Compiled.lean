import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery from the identity transfinite composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdentityTransfiniteRecoveryValues/article.tex --lean tests/GapIdentityTransfiniteRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdentityTransfiniteRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdentityTransfiniteRecoveryValues "article.tex" "fnv1a64:0bd753d28a953f96" with GapIdentityTransfiniteRecoveryValues.vocabulary
