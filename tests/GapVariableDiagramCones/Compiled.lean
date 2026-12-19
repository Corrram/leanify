import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cones as vertices with compatible families.
Regenerate the pin with

    lake exe leanify prepare tests/GapVariableDiagramCones/article.tex --lean tests/GapVariableDiagramCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVariableDiagramCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVariableDiagramCones "article.tex" "fnv1a64:fbd5aa7a072176a6" with GapVariableDiagramCones.vocabulary
