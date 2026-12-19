import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Accumulating maps of vectors.
Regenerate the pin with

    lake exe leanify prepare tests/GapVectorStateTraversals/article.tex --lean tests/GapVectorStateTraversals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVectorStateTraversals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVectorStateTraversals "article.tex" "fnv1a64:6dd26a2d74b9ec4f" with GapVectorStateTraversals.vocabulary
