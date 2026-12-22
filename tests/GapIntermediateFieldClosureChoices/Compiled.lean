import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fixed sets of field adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntermediateFieldClosureChoices/article.tex --lean tests/GapIntermediateFieldClosureChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntermediateFieldClosureChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntermediateFieldClosureChoices "article.tex" "fnv1a64:6347380f7aa53929" with GapIntermediateFieldClosureChoices.vocabulary
