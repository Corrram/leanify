import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Joins of saturated submonoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinsBySaturation/article.tex --lean tests/GapJoinsBySaturation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinsBySaturation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinsBySaturation "article.tex" "fnv1a64:23c6313516db5125" with GapJoinsBySaturation.vocabulary
