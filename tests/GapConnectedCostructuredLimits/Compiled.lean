import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Connected diagrams of costructured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapConnectedCostructuredLimits/article.tex --lean tests/GapConnectedCostructuredLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConnectedCostructuredLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConnectedCostructuredLimits "article.tex" "fnv1a64:d400a0124f9cc752" with GapConnectedCostructuredLimits.vocabulary
