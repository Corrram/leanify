import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the Day unit isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayUnitComponents/article.tex --lean tests/GapDayUnitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayUnitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayUnitComponents "article.tex" "fnv1a64:6dd5a1323baa005a" with GapDayUnitComponents.vocabulary
