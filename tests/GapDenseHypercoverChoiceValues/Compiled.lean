import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Covering sieve from the chosen dense hypercover.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseHypercoverChoiceValues/article.tex --lean tests/GapDenseHypercoverChoiceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseHypercoverChoiceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseHypercoverChoiceValues "article.tex" "fnv1a64:4aca9580f3df44ca" with GapDenseHypercoverChoiceValues.vocabulary
