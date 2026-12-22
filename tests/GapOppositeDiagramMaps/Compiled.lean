import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing natural transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeDiagramMaps/article.tex --lean tests/GapOppositeDiagramMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeDiagramMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeDiagramMaps "article.tex" "fnv1a64:09efebb488a75636" with GapOppositeDiagramMaps.vocabulary
