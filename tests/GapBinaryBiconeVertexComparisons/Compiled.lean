import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Binary bicone isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryBiconeVertexComparisons/article.tex --lean tests/GapBinaryBiconeVertexComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryBiconeVertexComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryBiconeVertexComparisons "article.tex" "fnv1a64:6164de9e081d909f" with GapBinaryBiconeVertexComparisons.vocabulary
