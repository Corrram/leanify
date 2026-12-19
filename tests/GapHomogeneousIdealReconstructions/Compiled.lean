import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cores and hulls of homogeneous ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomogeneousIdealReconstructions/article.tex --lean tests/GapHomogeneousIdealReconstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomogeneousIdealReconstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomogeneousIdealReconstructions "article.tex" "fnv1a64:7f51492cedd8e7ac" with GapHomogeneousIdealReconstructions.vocabulary
