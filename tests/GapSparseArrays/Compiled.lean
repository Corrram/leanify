import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Row decomposition of a finite count table.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseArrays/article.tex --lean tests/GapSparseArrays/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseArrays.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseArrays "article.tex" "fnv1a64:3499297cc2fc71df" with GapSparseArrays.vocabulary
