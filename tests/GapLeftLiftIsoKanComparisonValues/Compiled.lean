import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of universality across an isomorphism of left lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftIsoKanComparisonValues/article.tex --lean tests/GapLeftLiftIsoKanComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftIsoKanComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftIsoKanComparisonValues "article.tex" "fnv1a64:e01312d82231661b" with GapLeftLiftIsoKanComparisonValues.vocabulary
