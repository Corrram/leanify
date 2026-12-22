import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lines as combinatorial subspaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapCombinatorialLineCoordinates/article.tex --lean tests/GapCombinatorialLineCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCombinatorialLineCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCombinatorialLineCoordinates "article.tex" "fnv1a64:cc73280656effa4d" with GapCombinatorialLineCoordinates.vocabulary
