import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing a finite biproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteBiproductReindexing/article.tex --lean tests/GapFiniteBiproductReindexing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteBiproductReindexing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteBiproductReindexing "article.tex" "fnv1a64:f847ae725b31f846" with GapFiniteBiproductReindexing.vocabulary
