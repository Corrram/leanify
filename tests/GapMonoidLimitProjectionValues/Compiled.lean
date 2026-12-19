import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying projections of a limit of monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidLimitProjectionValues/article.tex --lean tests/GapMonoidLimitProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidLimitProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidLimitProjectionValues "article.tex" "fnv1a64:57bdbe08b2c281dc" with GapMonoidLimitProjectionValues.vocabulary
