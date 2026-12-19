import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unary, binary and paired encodings.
Regenerate the pin with

    lake exe leanify prepare tests/GapNumeralDecoding/article.tex --lean tests/GapNumeralDecoding/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNumeralDecoding.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNumeralDecoding "article.tex" "fnv1a64:8215269a5b40136f" with GapNumeralDecoding.vocabulary
