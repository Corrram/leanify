import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Orbit regions from a disjoint union.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrbitDecompositionRegions/article.tex --lean tests/GapOrbitDecompositionRegions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrbitDecompositionRegions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrbitDecompositionRegions "article.tex" "fnv1a64:9396a880ae67ec4f" with GapOrbitDecompositionRegions.vocabulary
