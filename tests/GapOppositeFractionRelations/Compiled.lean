import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fraction relations in the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeFractionRelations/article.tex --lean tests/GapOppositeFractionRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeFractionRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeFractionRelations "article.tex" "fnv1a64:b2c01e42822e1819" with GapOppositeFractionRelations.vocabulary
