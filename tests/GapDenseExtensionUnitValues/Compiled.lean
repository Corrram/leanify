import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of a dense functor along itself.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseExtensionUnitValues/article.tex --lean tests/GapDenseExtensionUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseExtensionUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseExtensionUnitValues "article.tex" "fnv1a64:fb9076269f8b7929" with GapDenseExtensionUnitValues.vocabulary
