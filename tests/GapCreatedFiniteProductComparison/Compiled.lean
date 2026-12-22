import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical comparison for a created finite product is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapCreatedFiniteProductComparison/article.tex --lean tests/GapCreatedFiniteProductComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCreatedFiniteProductComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCreatedFiniteProductComparison "article.tex" "fnv1a64:90001beb60a73919" with GapCreatedFiniteProductComparison.vocabulary
