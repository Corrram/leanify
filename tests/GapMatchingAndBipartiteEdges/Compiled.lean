import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mappings of graph edges.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatchingAndBipartiteEdges/article.tex --lean tests/GapMatchingAndBipartiteEdges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatchingAndBipartiteEdges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatchingAndBipartiteEdges "article.tex" "fnv1a64:a15efc66271f6400" with GapMatchingAndBipartiteEdges.vocabulary
