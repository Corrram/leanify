import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extremal objects in slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeSliceIdentities/article.tex --lean tests/GapRelativeSliceIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeSliceIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeSliceIdentities "article.tex" "fnv1a64:821c6baadb993ba8" with GapRelativeSliceIdentities.vocabulary
