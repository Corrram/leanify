import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): graph theory on a type of the article: the support, single-edge, empty, Hasse, Cayley and circulant graphs, the Laplacian and degree matrices, graphs between two sets, edge connectivity, universal vertices, the center, pullbacks.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphTheory/article.tex --lean tests/GapGraphTheory/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphTheory.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphTheory "article.tex" "fnv1a64:7e7c5a439a26ad92" with GapGraphTheory.vocabulary
