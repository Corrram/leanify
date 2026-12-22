import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing joins under duality.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeJoinUnit/article.tex --lean tests/GapOppositeJoinUnit/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeJoinUnit.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeJoinUnit "article.tex" "fnv1a64:493dd4e77611b3e9" with GapOppositeJoinUnit.vocabulary
