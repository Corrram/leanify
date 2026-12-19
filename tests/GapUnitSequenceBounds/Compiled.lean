import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bounds in the unit theorem.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitSequenceBounds/article.tex --lean tests/GapUnitSequenceBounds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitSequenceBounds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitSequenceBounds "article.tex" "fnv1a64:4dfd0e2abcc26a41" with GapUnitSequenceBounds.vocabulary
