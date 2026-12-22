import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normalized vertex operator coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalizedVertexModes/article.tex --lean tests/GapNormalizedVertexModes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalizedVertexModes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalizedVertexModes "article.tex" "fnv1a64:818deaf1c7b9051a" with GapNormalizedVertexModes.vocabulary
