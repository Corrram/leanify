import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology at a truncation boundary.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundaryHomologyComparison/article.tex --lean tests/GapBoundaryHomologyComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundaryHomologyComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundaryHomologyComparison "article.tex" "fnv1a64:b02eef0f3143e9f3" with GapBoundaryHomologyComparison.vocabulary
