import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Precomposition with the reflection unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapIncludedReflectionMaps/article.tex --lean tests/GapIncludedReflectionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIncludedReflectionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIncludedReflectionMaps "article.tex" "fnv1a64:3d44d1509e3816c1" with GapIncludedReflectionMaps.vocabulary
