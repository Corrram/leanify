import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through a universal costructured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalCostructuredArrowLifts/article.tex --lean tests/GapUniversalCostructuredArrowLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalCostructuredArrowLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalCostructuredArrowLifts "article.tex" "fnv1a64:597eabcb573cbca0" with GapUniversalCostructuredArrowLifts.vocabulary
