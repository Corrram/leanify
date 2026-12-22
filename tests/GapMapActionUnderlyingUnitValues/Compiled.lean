import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of the induced equivalence on actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMapActionUnderlyingUnitValues/article.tex --lean tests/GapMapActionUnderlyingUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMapActionUnderlyingUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMapActionUnderlyingUnitValues "article.tex" "fnv1a64:3543dcd83a54bc2e" with GapMapActionUnderlyingUnitValues.vocabulary
