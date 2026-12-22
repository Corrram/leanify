import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of marked elements along equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivalencePointsData/article.tex --lean tests/GapEquivalencePointsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivalencePointsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivalencePointsData "article.tex" "fnv1a64:fbad09046d786e7b" with GapEquivalencePointsData.vocabulary
