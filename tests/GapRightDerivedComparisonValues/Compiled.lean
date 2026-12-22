import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison induced by an isomorphism of functors on right derived functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightDerivedComparisonValues/article.tex --lean tests/GapRightDerivedComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightDerivedComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightDerivedComparisonValues "article.tex" "fnv1a64:0ab496a3b6d1b7ac" with GapRightDerivedComparisonValues.vocabulary
