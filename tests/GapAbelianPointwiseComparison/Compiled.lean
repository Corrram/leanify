import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing coimage and image pointwise.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianPointwiseComparison/article.tex --lean tests/GapAbelianPointwiseComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianPointwiseComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianPointwiseComparison "article.tex" "fnv1a64:1acca1f9cdaed012" with GapAbelianPointwiseComparison.vocabulary
