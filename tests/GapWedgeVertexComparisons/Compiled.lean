import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms of wedges.
Regenerate the pin with

    lake exe leanify prepare tests/GapWedgeVertexComparisons/article.tex --lean tests/GapWedgeVertexComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWedgeVertexComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWedgeVertexComparisons "article.tex" "fnv1a64:a1d485edc0f32fec" with GapWedgeVertexComparisons.vocabulary
