import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Slicing a cofiltered limit cone.
Regenerate the pin with

    lake exe leanify prepare tests/GapCofilteredSliceCones/article.tex --lean tests/GapCofilteredSliceCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCofilteredSliceCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCofilteredSliceCones "article.tex" "fnv1a64:02d79ce86b6f979c" with GapCofilteredSliceCones.vocabulary
