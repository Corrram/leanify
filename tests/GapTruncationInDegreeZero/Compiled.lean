import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering complexes after augmentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapTruncationInDegreeZero/article.tex --lean tests/GapTruncationInDegreeZero/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTruncationInDegreeZero.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTruncationInDegreeZero "article.tex" "fnv1a64:6d5d1295dcccb09b" with GapTruncationInDegreeZero.vocabulary
