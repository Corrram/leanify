import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent of the Jacobian.
Regenerate the pin with

    lake exe leanify prepare tests/GapJacobianDescent/article.tex --lean tests/GapJacobianDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJacobianDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJacobianDescent "article.tex" "fnv1a64:62b0a682f98c4cb9" with GapJacobianDescent.vocabulary
