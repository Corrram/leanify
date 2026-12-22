import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identities and changes of direction.
Regenerate the pin with

    lake exe leanify prepare tests/GapForgettingEdgeDirections/article.tex --lean tests/GapForgettingEdgeDirections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapForgettingEdgeDirections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapForgettingEdgeDirections "article.tex" "fnv1a64:311978c9a0b0ba22" with GapForgettingEdgeDirections.vocabulary
