import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Braiding on the universal components.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayBraidingUnits/article.tex --lean tests/GapDayBraidingUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayBraidingUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayBraidingUnits "article.tex" "fnv1a64:f93c51da39d29b93" with GapDayBraidingUnits.vocabulary
