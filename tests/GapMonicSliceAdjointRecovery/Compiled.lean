import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposition between direct image and pullback along a monomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonicSliceAdjointRecovery/article.tex --lean tests/GapMonicSliceAdjointRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonicSliceAdjointRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonicSliceAdjointRecovery "article.tex" "fnv1a64:cadeb0a4b566f5d7" with GapMonicSliceAdjointRecovery.vocabulary
