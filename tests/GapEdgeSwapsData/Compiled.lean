import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two-colorings of edges.
Regenerate the pin with

    lake exe leanify prepare tests/GapEdgeSwapsData/article.tex --lean tests/GapEdgeSwapsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEdgeSwapsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEdgeSwapsData "article.tex" "fnv1a64:4fee11a8bd94eb4a" with GapEdgeSwapsData.vocabulary
