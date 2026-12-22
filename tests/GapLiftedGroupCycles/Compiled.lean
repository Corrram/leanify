import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cycles in exact sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedGroupCycles/article.tex --lean tests/GapLiftedGroupCycles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedGroupCycles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedGroupCycles "article.tex" "fnv1a64:016152a630b903b8" with GapLiftedGroupCycles.vocabulary
