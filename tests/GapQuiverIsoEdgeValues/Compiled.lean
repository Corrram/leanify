import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The equivalences of vertices and arrows of isomorphic quivers.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuiverIsoEdgeValues/article.tex --lean tests/GapQuiverIsoEdgeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuiverIsoEdgeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuiverIsoEdgeValues "article.tex" "fnv1a64:3f6884aa82ea7ff6" with GapQuiverIsoEdgeValues.vocabulary
