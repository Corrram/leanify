import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two paths from a marked overlap.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseHypercoverLegs/article.tex --lean tests/GapDenseHypercoverLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseHypercoverLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseHypercoverLegs "article.tex" "fnv1a64:94f591cd777e8c3f" with GapDenseHypercoverLegs.vocabulary
