import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Opposite fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeFractionValues/article.tex --lean tests/GapOppositeFractionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeFractionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeFractionValues "article.tex" "fnv1a64:30403a10ca77d212" with GapOppositeFractionValues.vocabulary
