import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced multicospan isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseHypercoverMulticospanValues/article.tex --lean tests/GapDenseHypercoverMulticospanValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseHypercoverMulticospanValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseHypercoverMulticospanValues "article.tex" "fnv1a64:78601e3c977b39e4" with GapDenseHypercoverMulticospanValues.vocabulary
