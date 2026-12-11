import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the fields `complex` and `special` added from the ledger of what Mathlib has (`mathlib-gap/ledger.tsv`): Mathlib declarations that the ledger had skipped as said in other words: each claim uses the existing phrase.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoveredSpecial1/article.tex --lean tests/GapCoveredSpecial1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `complex` and `special`. (The fields are listed here, not in the article:
`lake exe leanify prepare` changes the pin only.) -/
def GapCoveredSpecial1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["special"]

#leanify_article GapCoveredSpecial1 "article.tex" "fnv1a64:fb8d6b21bf6e45f8" with GapCoveredSpecial1.vocabulary
