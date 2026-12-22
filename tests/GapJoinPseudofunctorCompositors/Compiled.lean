import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The compositors of the two join pseudofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinPseudofunctorCompositors/article.tex --lean tests/GapJoinPseudofunctorCompositors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinPseudofunctorCompositors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinPseudofunctorCompositors "article.tex" "fnv1a64:2270eff551640724" with GapJoinPseudofunctorCompositors.vocabulary
