import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects in products of discrete categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteProductEquivalences/article.tex --lean tests/GapDiscreteProductEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteProductEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteProductEquivalences "article.tex" "fnv1a64:3791ded47b7f528f" with GapDiscreteProductEquivalences.vocabulary
