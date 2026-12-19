import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Fibonacci recurrence.
Regenerate the pin with

    lake exe leanify prepare tests/GapFibonacciCharacteristicPolynomials/article.tex --lean tests/GapFibonacciCharacteristicPolynomials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFibonacciCharacteristicPolynomials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFibonacciCharacteristicPolynomials "article.tex" "fnv1a64:6d143f1c8baf8e40" with GapFibonacciCharacteristicPolynomials.vocabulary
