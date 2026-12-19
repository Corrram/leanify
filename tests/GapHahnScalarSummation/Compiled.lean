import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Summing the scalar action of families.
Regenerate the pin with

    lake exe leanify prepare tests/GapHahnScalarSummation/article.tex --lean tests/GapHahnScalarSummation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHahnScalarSummation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHahnScalarSummation "article.tex" "fnv1a64:c5d868b74a31785c" with GapHahnScalarSummation.vocabulary
