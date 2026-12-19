import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prime ideals and valuation overrings.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationPrimeCorrespondence/article.tex --lean tests/GapValuationPrimeCorrespondence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationPrimeCorrespondence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationPrimeCorrespondence "article.tex" "fnv1a64:ac478c3339853bc9" with GapValuationPrimeCorrespondence.vocabulary
