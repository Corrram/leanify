import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an isomorphism from the monoidal opposite.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalOppositeIsoRecovery/article.tex --lean tests/GapMonoidalOppositeIsoRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalOppositeIsoRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalOppositeIsoRecovery "article.tex" "fnv1a64:6b365234c5412f6d" with GapMonoidalOppositeIsoRecovery.vocabulary
