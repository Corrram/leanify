import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps of three types, families and sets of real functions, numbers after a noun over another type, entries without a type (numbers, sequences, the complex plane), classes over another type.
Regenerate the pin with

    lake exe leanify prepare tests/GapRoundFourB1/article.tex --lean tests/GapRoundFourB1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRoundFourB1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRoundFourB1 "article.tex" "fnv1a64:acfb925e3de028be" with GapRoundFourB1.vocabulary
