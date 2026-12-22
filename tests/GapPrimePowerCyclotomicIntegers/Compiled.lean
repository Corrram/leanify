import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral bases of cyclotomic fields of prime power order.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrimePowerCyclotomicIntegers/article.tex --lean tests/GapPrimePowerCyclotomicIntegers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrimePowerCyclotomicIntegers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrimePowerCyclotomicIntegers "article.tex" "fnv1a64:6bde8c5a1390895a" with GapPrimePowerCyclotomicIntegers.vocabulary
