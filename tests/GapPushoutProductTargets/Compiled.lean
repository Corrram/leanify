import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Targets of pushout product comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutProductTargets/article.tex --lean tests/GapPushoutProductTargets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutProductTargets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutProductTargets "article.tex" "fnv1a64:fba59d94f30b56f2" with GapPushoutProductTargets.vocabulary
