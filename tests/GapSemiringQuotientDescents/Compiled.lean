import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filtered descent for semirings.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemiringQuotientDescents/article.tex --lean tests/GapSemiringQuotientDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemiringQuotientDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemiringQuotientDescents "article.tex" "fnv1a64:526bc609c0bd5fc9" with GapSemiringQuotientDescents.vocabulary
