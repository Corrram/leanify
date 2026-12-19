import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a diagonal filler after passage to the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeSquareLiftRecovery/article.tex --lean tests/GapOppositeSquareLiftRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeSquareLiftRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeSquareLiftRecovery "article.tex" "fnv1a64:0886e05ed93804e2" with GapOppositeSquareLiftRecovery.vocabulary
