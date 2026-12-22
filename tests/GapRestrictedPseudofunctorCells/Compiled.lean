import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components in full subcategories.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedPseudofunctorCells/article.tex --lean tests/GapRestrictedPseudofunctorCells/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedPseudofunctorCells.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedPseudofunctorCells "article.tex" "fnv1a64:e864de28e073d35a" with GapRestrictedPseudofunctorCells.vocabulary
