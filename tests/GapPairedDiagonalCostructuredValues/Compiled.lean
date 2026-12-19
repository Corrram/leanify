import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two projections of a span viewed over either endpoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairedDiagonalCostructuredValues/article.tex --lean tests/GapPairedDiagonalCostructuredValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairedDiagonalCostructuredValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairedDiagonalCostructuredValues "article.tex" "fnv1a64:79def32bd485891c" with GapPairedDiagonalCostructuredValues.vocabulary
