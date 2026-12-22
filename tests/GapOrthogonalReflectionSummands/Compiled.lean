import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A summand of the coproduct map for orthogonal reflection.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrthogonalReflectionSummands/article.tex --lean tests/GapOrthogonalReflectionSummands/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrthogonalReflectionSummands.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrthogonalReflectionSummands "article.tex" "fnv1a64:e868862eac9c28cd" with GapOrthogonalReflectionSummands.vocabulary
