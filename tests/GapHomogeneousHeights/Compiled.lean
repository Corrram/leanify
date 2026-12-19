import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Height bounds for homogeneous polynomial evaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomogeneousHeights/article.tex --lean tests/GapHomogeneousHeights/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomogeneousHeights.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomogeneousHeights "article.tex" "fnv1a64:2e1e68733b7134b0" with GapHomogeneousHeights.vocabulary
