import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition preserves the underlying one-cell action.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictlyUnitaryCompositeValues/article.tex --lean tests/GapStrictlyUnitaryCompositeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictlyUnitaryCompositeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictlyUnitaryCompositeValues "article.tex" "fnv1a64:0d9e7b01623e402c" with GapStrictlyUnitaryCompositeValues.vocabulary
