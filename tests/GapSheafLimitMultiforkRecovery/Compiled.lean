import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The sheaf multifork of a presheaf limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafLimitMultiforkRecovery/article.tex --lean tests/GapSheafLimitMultiforkRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafLimitMultiforkRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafLimitMultiforkRecovery "article.tex" "fnv1a64:dc5117169e6116b2" with GapSheafLimitMultiforkRecovery.vocabulary
