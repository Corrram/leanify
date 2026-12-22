import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the coslice projection comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderProjectionIdentityValues/article.tex --lean tests/GapUnderProjectionIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderProjectionIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderProjectionIdentityValues "article.tex" "fnv1a64:20fb8ec7c99997ef" with GapUnderProjectionIdentityValues.vocabulary
