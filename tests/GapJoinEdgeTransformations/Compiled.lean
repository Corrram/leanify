import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The transformation of join edges.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinEdgeTransformations/article.tex --lean tests/GapJoinEdgeTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinEdgeTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinEdgeTransformations "article.tex" "fnv1a64:8997d2c169aa42ed" with GapJoinEdgeTransformations.vocabulary
