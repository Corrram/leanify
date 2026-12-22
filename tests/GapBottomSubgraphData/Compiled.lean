import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The graph with no vertices.
Regenerate the pin with

    lake exe leanify prepare tests/GapBottomSubgraphData/article.tex --lean tests/GapBottomSubgraphData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBottomSubgraphData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBottomSubgraphData "article.tex" "fnv1a64:488c113e5218bf09" with GapBottomSubgraphData.vocabulary
