import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal left extensions under compatible diagram isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftUniversalDiagramIsoValues/article.tex --lean tests/GapLeftUniversalDiagramIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftUniversalDiagramIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftUniversalDiagramIsoValues "article.tex" "fnv1a64:3908ff508dcca066" with GapLeftUniversalDiagramIsoValues.vocabulary
