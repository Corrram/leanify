import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping a multifork leg.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappedMultiforkLegs/article.tex --lean tests/GapMappedMultiforkLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappedMultiforkLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappedMultiforkLegs "article.tex" "fnv1a64:d25b0c927df7882f" with GapMappedMultiforkLegs.vocabulary
