import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms of disjoint sums of graphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphSumTransport/article.tex --lean tests/GapGraphSumTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphSumTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphSumTransport "article.tex" "fnv1a64:848df830f9e5be20" with GapGraphSumTransport.vocabulary
