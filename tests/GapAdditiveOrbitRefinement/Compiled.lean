import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Additive orbit decomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveOrbitRefinement/article.tex --lean tests/GapAdditiveOrbitRefinement/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveOrbitRefinement.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveOrbitRefinement "article.tex" "fnv1a64:06b172f77aa58dab" with GapAdditiveOrbitRefinement.vocabulary
