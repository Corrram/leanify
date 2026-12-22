import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of transformations respecting integral shifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegerShiftComposites/article.tex --lean tests/GapIntegerShiftComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegerShiftComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegerShiftComposites "article.tex" "fnv1a64:ed0d8a1a9579c0e8" with GapIntegerShiftComposites.vocabulary
