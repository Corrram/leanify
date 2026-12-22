import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting group homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalGroupHomLifts/article.tex --lean tests/GapInternalGroupHomLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalGroupHomLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalGroupHomLifts "article.tex" "fnv1a64:e0ccdc503f0063b1" with GapInternalGroupHomLifts.vocabulary
