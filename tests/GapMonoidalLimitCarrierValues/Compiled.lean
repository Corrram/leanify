import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Carrier of a limit of monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalLimitCarrierValues/article.tex --lean tests/GapMonoidalLimitCarrierValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalLimitCarrierValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalLimitCarrierValues "article.tex" "fnv1a64:6c4257718a390a92" with GapMonoidalLimitCarrierValues.vocabulary
