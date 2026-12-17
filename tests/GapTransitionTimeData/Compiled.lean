import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Step counts of a partial transition.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransitionTimeData/article.tex --lean tests/GapTransitionTimeData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransitionTimeData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransitionTimeData "article.tex" "fnv1a64:db0ea85826b2723c" with GapTransitionTimeData.vocabulary
