import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit as an isomorphism given an isomorphic composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjunctionUnitIsoArrowValues/article.tex --lean tests/GapAdjunctionUnitIsoArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjunctionUnitIsoArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjunctionUnitIsoArrowValues "article.tex" "fnv1a64:60faefa74e9a2369" with GapAdjunctionUnitIsoArrowValues.vocabulary
