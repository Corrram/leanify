import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The pullback of an exponentiable morphism is a left adjoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapExponentiablePullbackValues/article.tex --lean tests/GapExponentiablePullbackValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExponentiablePullbackValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExponentiablePullbackValues "article.tex" "fnv1a64:77a41fa94c9a5525" with GapExponentiablePullbackValues.vocabulary
