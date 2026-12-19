import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjoining a unit to a star subalgebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapProperStarUnitizations/article.tex --lean tests/GapProperStarUnitizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProperStarUnitizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProperStarUnitizations "article.tex" "fnv1a64:e7f46868944da537" with GapProperStarUnitizations.vocabulary
