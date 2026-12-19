import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Removing a distinguished point from a derangement.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerangementDecompositions/article.tex --lean tests/GapDerangementDecompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerangementDecompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerangementDecompositions "article.tex" "fnv1a64:887599e40930f54f" with GapDerangementDecompositions.vocabulary
