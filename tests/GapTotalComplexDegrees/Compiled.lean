import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Degree and sign conventions for total complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapTotalComplexDegrees/article.tex --lean tests/GapTotalComplexDegrees/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTotalComplexDegrees.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTotalComplexDegrees "article.tex" "fnv1a64:11d5fcc6c7d2552b" with GapTotalComplexDegrees.vocabulary
