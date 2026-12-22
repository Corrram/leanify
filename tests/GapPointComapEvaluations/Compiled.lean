import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a point pulled back along a functor of sites.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointComapEvaluations/article.tex --lean tests/GapPointComapEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointComapEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointComapEvaluations "article.tex" "fnv1a64:3d0c8913c9a33d4e" with GapPointComapEvaluations.vocabulary
