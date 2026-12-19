import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Counting edges of walks.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphWalkLengths/article.tex --lean tests/GapGraphWalkLengths/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphWalkLengths.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphWalkLengths "article.tex" "fnv1a64:30c98cd9497faf33" with GapGraphWalkLengths.vocabulary
