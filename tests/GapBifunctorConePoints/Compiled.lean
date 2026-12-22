import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cones and cocones under a bifunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorConePoints/article.tex --lean tests/GapBifunctorConePoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorConePoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorConePoints "article.tex" "fnv1a64:d78e4ffd8c116e1f" with GapBifunctorConePoints.vocabulary
