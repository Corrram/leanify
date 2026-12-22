import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Low degree cycles.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupCycleInclusions/article.tex --lean tests/GapGroupCycleInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupCycleInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupCycleInclusions "article.tex" "fnv1a64:7a3a655a30169eca" with GapGroupCycleInclusions.vocabulary
