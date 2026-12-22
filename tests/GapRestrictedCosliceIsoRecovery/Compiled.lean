import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a restricted coslice isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCosliceIsoRecovery/article.tex --lean tests/GapRestrictedCosliceIsoRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCosliceIsoRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCosliceIsoRecovery "article.tex" "fnv1a64:fe3521a8e389b6d8" with GapRestrictedCosliceIsoRecovery.vocabulary
