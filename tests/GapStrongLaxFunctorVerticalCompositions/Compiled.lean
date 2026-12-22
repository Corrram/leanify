import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Vertical composition of strong transformations between lax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongLaxFunctorVerticalCompositions/article.tex --lean tests/GapStrongLaxFunctorVerticalCompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongLaxFunctorVerticalCompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongLaxFunctorVerticalCompositions "article.tex" "fnv1a64:b45fabe40b001995" with GapStrongLaxFunctorVerticalCompositions.vocabulary
