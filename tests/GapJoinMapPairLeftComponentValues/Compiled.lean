import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left restriction of a pair of functors on joins.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinMapPairLeftComponentValues/article.tex --lean tests/GapJoinMapPairLeftComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinMapPairLeftComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinMapPairLeftComponentValues "article.tex" "fnv1a64:20fef10906df95a0" with GapJoinMapPairLeftComponentValues.vocabulary
