import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left component of a dense hypercover multicospan map.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseHypercoverCospanComponents/article.tex --lean tests/GapDenseHypercoverCospanComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseHypercoverCospanComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseHypercoverCospanComponents "article.tex" "fnv1a64:b975b4243fb5347e" with GapDenseHypercoverCospanComponents.vocabulary
