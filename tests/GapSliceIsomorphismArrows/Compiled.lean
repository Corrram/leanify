import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An isomorphism over a fixed object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceIsomorphismArrows/article.tex --lean tests/GapSliceIsomorphismArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceIsomorphismArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceIsomorphismArrows "article.tex" "fnv1a64:f1c4c4bad9d88bf7" with GapSliceIsomorphismArrows.vocabulary
