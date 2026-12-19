import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing a pointwise product.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseProductReindexing/article.tex --lean tests/GapPointwiseProductReindexing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseProductReindexing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseProductReindexing "article.tex" "fnv1a64:c8e900259f6a71ed" with GapPointwiseProductReindexing.vocabulary
