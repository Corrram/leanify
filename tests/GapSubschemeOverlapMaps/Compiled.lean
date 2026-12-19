import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Gluing along affine overlaps.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubschemeOverlapMaps/article.tex --lean tests/GapSubschemeOverlapMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubschemeOverlapMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubschemeOverlapMaps "article.tex" "fnv1a64:81d9b7d6ce9eb964" with GapSubschemeOverlapMaps.vocabulary
