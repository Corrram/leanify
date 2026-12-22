import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two coproduct identities for an orthogonal reflection.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrthogonalReflectionCoproductLegs/article.tex --lean tests/GapOrthogonalReflectionCoproductLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrthogonalReflectionCoproductLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrthogonalReflectionCoproductLegs "article.tex" "fnv1a64:731f91a79fa54c2a" with GapOrthogonalReflectionCoproductLegs.vocabulary
