import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending weights on primes.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrimeWeightsData/article.tex --lean tests/GapPrimeWeightsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrimeWeightsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrimeWeightsData "article.tex" "fnv1a64:ac39cbe83b6ea088" with GapPrimeWeightsData.vocabulary
