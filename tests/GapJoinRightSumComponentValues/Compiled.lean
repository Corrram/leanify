import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right comparison for the sum inclusion of a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinRightSumComponentValues/article.tex --lean tests/GapJoinRightSumComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinRightSumComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinRightSumComponentValues "article.tex" "fnv1a64:11120247c1e07edb" with GapJoinRightSumComponentValues.vocabulary
