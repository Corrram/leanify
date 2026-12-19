import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Clearing the denominator in the Jacobian addition factor.
Regenerate the pin with

    lake exe leanify prepare tests/GapJacobianAdditionScaleValues/article.tex --lean tests/GapJacobianAdditionScaleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJacobianAdditionScaleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJacobianAdditionScaleValues "article.tex" "fnv1a64:e16cb2950da6741b" with GapJacobianAdditionScaleValues.vocabulary
