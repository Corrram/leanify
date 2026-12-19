import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposing a morphism in a restricted slice category.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedSliceTransposeRecovery/article.tex --lean tests/GapRestrictedSliceTransposeRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedSliceTransposeRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedSliceTransposeRecovery "article.tex" "fnv1a64:decafb871983fab6" with GapRestrictedSliceTransposeRecovery.vocabulary
