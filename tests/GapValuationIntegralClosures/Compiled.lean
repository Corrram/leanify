import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing integral closures of valuation rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationIntegralClosures/article.tex --lean tests/GapValuationIntegralClosures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationIntegralClosures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationIntegralClosures "article.tex" "fnv1a64:e149de9819a08f14" with GapValuationIntegralClosures.vocabulary
