import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Classification by closed sieves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafTruthPullbacks/article.tex --lean tests/GapSheafTruthPullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafTruthPullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafTruthPullbacks "article.tex" "fnv1a64:972250a536b33de4" with GapSheafTruthPullbacks.vocabulary
