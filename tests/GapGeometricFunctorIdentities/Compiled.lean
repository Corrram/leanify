import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity maps on the Grassmannian and the Picard group.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeometricFunctorIdentities/article.tex --lean tests/GapGeometricFunctorIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeometricFunctorIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeometricFunctorIdentities "article.tex" "fnv1a64:2635aa048b42d676" with GapGeometricFunctorIdentities.vocabulary
