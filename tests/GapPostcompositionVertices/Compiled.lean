import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Vertices in slices and coslices.
Regenerate the pin with

    lake exe leanify prepare tests/GapPostcompositionVertices/article.tex --lean tests/GapPostcompositionVertices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPostcompositionVertices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPostcompositionVertices "article.tex" "fnv1a64:636c9a1a2de9674c" with GapPostcompositionVertices.vocabulary
