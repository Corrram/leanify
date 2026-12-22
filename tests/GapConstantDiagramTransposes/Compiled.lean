import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposition of cone and cocone legs.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantDiagramTransposes/article.tex --lean tests/GapConstantDiagramTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantDiagramTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantDiagramTransposes "article.tex" "fnv1a64:e9620cee835eda93" with GapConstantDiagramTransposes.vocabulary
