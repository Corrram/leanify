import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constructing weak pullback cones.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakPullbackConstructions/article.tex --lean tests/GapWeakPullbackConstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakPullbackConstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakPullbackConstructions "article.tex" "fnv1a64:cd250d13bedbae9b" with GapWeakPullbackConstructions.vocabulary
