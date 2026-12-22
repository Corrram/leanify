import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Closed points over an algebraically closed field.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalClosedPoints/article.tex --lean tests/GapRationalClosedPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalClosedPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalClosedPoints "article.tex" "fnv1a64:d32d401257753539" with GapRationalClosedPoints.vocabulary
