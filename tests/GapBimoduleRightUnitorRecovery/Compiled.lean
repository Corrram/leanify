import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery by the inverse bimodule right unitor.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimoduleRightUnitorRecovery/article.tex --lean tests/GapBimoduleRightUnitorRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimoduleRightUnitorRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimoduleRightUnitorRecovery "article.tex" "fnv1a64:e2ec7ee982543ccf" with GapBimoduleRightUnitorRecovery.vocabulary
