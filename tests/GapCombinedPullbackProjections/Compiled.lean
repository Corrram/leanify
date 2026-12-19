import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projections from a combined family of pullbacks.
Regenerate the pin with

    lake exe leanify prepare tests/GapCombinedPullbackProjections/article.tex --lean tests/GapCombinedPullbackProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCombinedPullbackProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCombinedPullbackProjections "article.tex" "fnv1a64:4c175550f6b58409" with GapCombinedPullbackProjections.vocabulary
