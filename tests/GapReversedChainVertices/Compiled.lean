import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing the vertices of a chain.
Regenerate the pin with

    lake exe leanify prepare tests/GapReversedChainVertices/article.tex --lean tests/GapReversedChainVertices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReversedChainVertices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReversedChainVertices "article.tex" "fnv1a64:bf8c055a2f53b484" with GapReversedChainVertices.vocabulary
