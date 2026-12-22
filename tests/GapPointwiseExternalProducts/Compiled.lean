import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two evaluations of the external product.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseExternalProducts/article.tex --lean tests/GapPointwiseExternalProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseExternalProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseExternalProducts "article.tex" "fnv1a64:3e5bd3c3b0aefda4" with GapPointwiseExternalProducts.vocabulary
