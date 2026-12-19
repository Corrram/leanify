import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting universal diagrams over a vertex map.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedUniversalVertices/article.tex --lean tests/GapLiftedUniversalVertices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedUniversalVertices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedUniversalVertices "article.tex" "fnv1a64:04abafc4228d0234" with GapLiftedUniversalVertices.vocabulary
