import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition in the diagram defining the plus construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapPlusDiagramTransformationValues/article.tex --lean tests/GapPlusDiagramTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPlusDiagramTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPlusDiagramTransformationValues "article.tex" "fnv1a64:1adbc004a1c38dcb" with GapPlusDiagramTransformationValues.vocabulary
