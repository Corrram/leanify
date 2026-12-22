import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Precomposition of costructured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredPrecompositionLegs/article.tex --lean tests/GapCostructuredPrecompositionLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredPrecompositionLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredPrecompositionLegs "article.tex" "fnv1a64:2a06575e21558e8f" with GapCostructuredPrecompositionLegs.vocabulary
