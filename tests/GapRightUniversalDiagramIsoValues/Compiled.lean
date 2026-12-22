import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal right extensions under compatible diagram isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightUniversalDiagramIsoValues/article.tex --lean tests/GapRightUniversalDiagramIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightUniversalDiagramIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightUniversalDiagramIsoValues "article.tex" "fnv1a64:25dd78dd716b02ff" with GapRightUniversalDiagramIsoValues.vocabulary
