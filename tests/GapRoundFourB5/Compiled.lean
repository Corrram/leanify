import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps of three types, families and sets of real functions, numbers after a noun over another type, entries without a type (numbers, sequences, the complex plane), classes over another type.
Regenerate the pin with

    lake exe leanify prepare tests/GapRoundFourB5/article.tex --lean tests/GapRoundFourB5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRoundFourB5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapRoundFourB5 "article.tex" "fnv1a64:6eceb7eebf275f3c" with GapRoundFourB5.vocabulary
