import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An additive valuation on a quotient.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveValuationQuotients/article.tex --lean tests/GapAdditiveValuationQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveValuationQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveValuationQuotients "article.tex" "fnv1a64:fe9ebbfc163e1832" with GapAdditiveValuationQuotients.vocabulary
