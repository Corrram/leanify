import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplicative orbit decomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultiplicativeOrbitRefinement/article.tex --lean tests/GapMultiplicativeOrbitRefinement/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultiplicativeOrbitRefinement.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultiplicativeOrbitRefinement "article.tex" "fnv1a64:85cc1e5f1beed213" with GapMultiplicativeOrbitRefinement.vocabulary
