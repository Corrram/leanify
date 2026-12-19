import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Testing matching families on pairwise pullbacks.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatchingPullbackCriteria/article.tex --lean tests/GapMatchingPullbackCriteria/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatchingPullbackCriteria.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatchingPullbackCriteria "article.tex" "fnv1a64:bd081b41b9f4a310" with GapMatchingPullbackCriteria.vocabulary
