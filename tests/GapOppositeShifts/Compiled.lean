import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing shifts and triangles.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeShifts/article.tex --lean tests/GapOppositeShifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeShifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeShifts "article.tex" "fnv1a64:99921978d5b04375" with GapOppositeShifts.vocabulary
