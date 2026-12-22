import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of universality across an isomorphism of left extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionIsoKanComparisonValues/article.tex --lean tests/GapLeftExtensionIsoKanComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionIsoKanComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionIsoKanComparisonValues "article.tex" "fnv1a64:456492250e401449" with GapLeftExtensionIsoKanComparisonValues.vocabulary
