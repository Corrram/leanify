import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentials of mapping cones.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeDiagramMaps/article.tex --lean tests/GapConeDiagramMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeDiagramMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeDiagramMaps "article.tex" "fnv1a64:05e2931d821a1dec" with GapConeDiagramMaps.vocabulary
