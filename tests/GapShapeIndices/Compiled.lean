import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Indices of spans and cospans.
Regenerate the pin with

    lake exe leanify prepare tests/GapShapeIndices/article.tex --lean tests/GapShapeIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShapeIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShapeIndices "article.tex" "fnv1a64:61c01da82bda1e26" with GapShapeIndices.vocabulary
