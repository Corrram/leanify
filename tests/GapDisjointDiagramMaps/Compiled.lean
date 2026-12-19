import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows in disjoint unions of diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointDiagramMaps/article.tex --lean tests/GapDisjointDiagramMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointDiagramMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointDiagramMaps "article.tex" "fnv1a64:c9942b1b530ead37" with GapDisjointDiagramMaps.vocabulary
