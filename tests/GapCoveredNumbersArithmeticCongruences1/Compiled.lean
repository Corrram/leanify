import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the fields `numbers` and `arithmetic` added from the ledger of what Mathlib has (`mathlib-gap/ledger.tsv`): Mathlib declarations that the ledger had skipped as said in other words: each claim uses the existing phrase.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoveredNumbersArithmeticCongruences1/article.tex --lean tests/GapCoveredNumbersArithmeticCongruences1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `numbers` and `arithmetic`. (The fields are listed here, not in the article:
`lake exe leanify prepare` changes the pin only.) -/
def GapCoveredNumbersArithmeticCongruences1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "arithmetic", "congruences"]

#leanify_article GapCoveredNumbersArithmeticCongruences1 "article.tex" "fnv1a64:646617bcdda65d27" with GapCoveredNumbersArithmeticCongruences1.vocabulary
