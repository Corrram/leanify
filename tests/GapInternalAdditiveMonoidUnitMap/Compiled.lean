import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preservation of the zero by a morphism of internal additive monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalAdditiveMonoidUnitMap/article.tex --lean tests/GapInternalAdditiveMonoidUnitMap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalAdditiveMonoidUnitMap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalAdditiveMonoidUnitMap "article.tex" "fnv1a64:0f27b952ea40d2bd" with GapInternalAdditiveMonoidUnitMap.vocabulary
