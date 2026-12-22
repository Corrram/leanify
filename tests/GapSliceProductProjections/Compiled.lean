import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products in a slice as pullbacks.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceProductProjections/article.tex --lean tests/GapSliceProductProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceProductProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceProductProjections "article.tex" "fnv1a64:447797a5aeb7245e" with GapSliceProductProjections.vocabulary
