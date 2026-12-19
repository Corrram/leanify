import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a weak limit lift from the cone morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakLimitLiftReconstruction/article.tex --lean tests/GapWeakLimitLiftReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakLimitLiftReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakLimitLiftReconstruction "article.tex" "fnv1a64:db0eeba283af6d20" with GapWeakLimitLiftReconstruction.vocabulary
