import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral elements for the fraction field valuation.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionFieldValuationRing/article.tex --lean tests/GapFractionFieldValuationRing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionFieldValuationRing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionFieldValuationRing "article.tex" "fnv1a64:7a1305488d18533c" with GapFractionFieldValuationRing.vocabulary
