import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left comparison for the sum inclusion of a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinLeftSumComponentValues/article.tex --lean tests/GapJoinLeftSumComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinLeftSumComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinLeftSumComponentValues "article.tex" "fnv1a64:bf0b6f7ea42ed5ce" with GapJoinLeftSumComponentValues.vocabulary
