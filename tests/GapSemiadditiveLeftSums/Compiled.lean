import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Addition from biproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemiadditiveLeftSums/article.tex --lean tests/GapSemiadditiveLeftSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemiadditiveLeftSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemiadditiveLeftSums "article.tex" "fnv1a64:c524e5542a7e73a4" with GapSemiadditiveLeftSums.vocabulary
