import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Small restriction of a covering family.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroHypercoverSmallRestrictionValues/article.tex --lean tests/GapZeroHypercoverSmallRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroHypercoverSmallRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroHypercoverSmallRestrictionValues "article.tex" "fnv1a64:9a0c8ca295678ddb" with GapZeroHypercoverSmallRestrictionValues.vocabulary
