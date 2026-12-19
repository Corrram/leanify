import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Downward factorisations after precomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapDownwardSquarePrecompositionValues/article.tex --lean tests/GapDownwardSquarePrecompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDownwardSquarePrecompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDownwardSquarePrecompositionValues "article.tex" "fnv1a64:79ca64b53e7b9d2c" with GapDownwardSquarePrecompositionValues.vocabulary
