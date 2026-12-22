import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The additive valuation associated to a prime.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrimeMultiplicityValuations/article.tex --lean tests/GapPrimeMultiplicityValuations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrimeMultiplicityValuations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrimeMultiplicityValuations "article.tex" "fnv1a64:897dad4f7a10561f" with GapPrimeMultiplicityValuations.vocabulary
