import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cones in slices and cocones in coslices.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedSliceCones/article.tex --lean tests/GapLiftedSliceCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedSliceCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedSliceCones "article.tex" "fnv1a64:616009dd8ddf13b2" with GapLiftedSliceCones.vocabulary
