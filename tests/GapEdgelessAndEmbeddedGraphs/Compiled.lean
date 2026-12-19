import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graph presentations and copies.
Regenerate the pin with

    lake exe leanify prepare tests/GapEdgelessAndEmbeddedGraphs/article.tex --lean tests/GapEdgelessAndEmbeddedGraphs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEdgelessAndEmbeddedGraphs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEdgelessAndEmbeddedGraphs "article.tex" "fnv1a64:0a72cd96d3c748e2" with GapEdgelessAndEmbeddedGraphs.vocabulary
