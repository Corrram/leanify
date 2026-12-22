import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Primes over a localized base.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedPrimes/article.tex --lean tests/GapLocalizedPrimes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedPrimes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedPrimes "article.tex" "fnv1a64:5bf52c169dd8f33c" with GapLocalizedPrimes.vocabulary
