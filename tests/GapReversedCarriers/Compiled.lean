import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Opposite addition and product presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapReversedCarriers/article.tex --lean tests/GapReversedCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReversedCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReversedCarriers "article.tex" "fnv1a64:4848ac93921943ad" with GapReversedCarriers.vocabulary
