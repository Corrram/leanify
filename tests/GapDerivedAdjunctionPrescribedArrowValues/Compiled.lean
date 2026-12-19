import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The prescribed transformations of a derived adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivedAdjunctionPrescribedArrowValues/article.tex --lean tests/GapDerivedAdjunctionPrescribedArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivedAdjunctionPrescribedArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivedAdjunctionPrescribedArrowValues "article.tex" "fnv1a64:fc24e1c96c831707" with GapDerivedAdjunctionPrescribedArrowValues.vocabulary
