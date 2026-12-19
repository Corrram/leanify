import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Direct sums over fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectSumFibers/article.tex --lean tests/GapDirectSumFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectSumFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectSumFibers "article.tex" "fnv1a64:3eccadcf0b9460d0" with GapDirectSumFibers.vocabulary
