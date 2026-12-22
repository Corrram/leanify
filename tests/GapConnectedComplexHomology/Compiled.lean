import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology away from the connecting arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapConnectedComplexHomology/article.tex --lean tests/GapConnectedComplexHomology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConnectedComplexHomology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConnectedComplexHomology "article.tex" "fnv1a64:cc43337fe8053c78" with GapConnectedComplexHomology.vocabulary
