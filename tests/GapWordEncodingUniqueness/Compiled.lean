import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Word encodings.
Regenerate the pin with

    lake exe leanify prepare tests/GapWordEncodingUniqueness/article.tex --lean tests/GapWordEncodingUniqueness/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWordEncodingUniqueness.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWordEncodingUniqueness "article.tex" "fnv1a64:8d6f2b830dddb7cf" with GapWordEncodingUniqueness.vocabulary
