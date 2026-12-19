import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structural isomorphisms for shifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftIsomorphisms/article.tex --lean tests/GapShiftIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftIsomorphisms "article.tex" "fnv1a64:63512e47cc2c919b" with GapShiftIsomorphisms.vocabulary
