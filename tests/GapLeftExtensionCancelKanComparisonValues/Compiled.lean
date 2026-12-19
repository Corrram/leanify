import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancelling an identity in a universal left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionCancelKanComparisonValues/article.tex --lean tests/GapLeftExtensionCancelKanComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionCancelKanComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionCancelKanComparisonValues "article.tex" "fnv1a64:1b6c52a743c6f44b" with GapLeftExtensionCancelKanComparisonValues.vocabulary
