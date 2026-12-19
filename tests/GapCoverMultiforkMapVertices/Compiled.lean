import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The vertex comparison for a mapped cover multifork.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverMultiforkMapVertices/article.tex --lean tests/GapCoverMultiforkMapVertices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverMultiforkMapVertices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverMultiforkMapVertices "article.tex" "fnv1a64:1ebcca6980011d57" with GapCoverMultiforkMapVertices.vocabulary
