import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension classes as derived morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftedStalkMorphisms/article.tex --lean tests/GapShiftedStalkMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftedStalkMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftedStalkMorphisms "article.tex" "fnv1a64:a83fa619c95931c6" with GapShiftedStalkMorphisms.vocabulary
