import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of absolute universality across an isomorphism of left extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionIsoAbsoluteComparisonValues/article.tex --lean tests/GapLeftExtensionIsoAbsoluteComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionIsoAbsoluteComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionIsoAbsoluteComparisonValues "article.tex" "fnv1a64:e8466625815a079d" with GapLeftExtensionIsoAbsoluteComparisonValues.vocabulary
