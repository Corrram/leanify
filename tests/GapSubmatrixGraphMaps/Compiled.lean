import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps induced by adjacency submatrices.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmatrixGraphMaps/article.tex --lean tests/GapSubmatrixGraphMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmatrixGraphMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmatrixGraphMaps "article.tex" "fnv1a64:5a788e7ead2cce45" with GapSubmatrixGraphMaps.vocabulary
