import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reflection in the Jacobian addition formula.
Regenerate the pin with

    lake exe leanify prepare tests/GapJacobianAddOrdinateFormulas/article.tex --lean tests/GapJacobianAddOrdinateFormulas/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJacobianAddOrdinateFormulas.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJacobianAddOrdinateFormulas "article.tex" "fnv1a64:ad501ee26c4044c2" with GapJacobianAddOrdinateFormulas.vocabulary
