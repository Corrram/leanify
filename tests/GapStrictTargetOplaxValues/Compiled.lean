import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects in the oplax functor from a locally discrete source.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictTargetOplaxValues/article.tex --lean tests/GapStrictTargetOplaxValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictTargetOplaxValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictTargetOplaxValues "article.tex" "fnv1a64:4702922bdd550b5f" with GapStrictTargetOplaxValues.vocabulary
