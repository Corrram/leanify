import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite coordinates and successive truncation.
Regenerate the pin with

    lake exe leanify prepare tests/GapWittTruncationTests/article.tex --lean tests/GapWittTruncationTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWittTruncationTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWittTruncationTests "article.tex" "fnv1a64:729b463a0c46716e" with GapWittTruncationTests.vocabulary
