import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coefficients of Jacobian relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapJacobianWitnesses/article.tex --lean tests/GapJacobianWitnesses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJacobianWitnesses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJacobianWitnesses "article.tex" "fnv1a64:823ef7927d38e410" with GapJacobianWitnesses.vocabulary
