import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the slice projection comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapOverProjectionIdentityValues/article.tex --lean tests/GapOverProjectionIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOverProjectionIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOverProjectionIdentityValues "article.tex" "fnv1a64:e6e2b35e711306f5" with GapOverProjectionIdentityValues.vocabulary
