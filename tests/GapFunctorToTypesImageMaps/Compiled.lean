import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of natural transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorToTypesImageMaps/article.tex --lean tests/GapFunctorToTypesImageMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorToTypesImageMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorToTypesImageMaps "article.tex" "fnv1a64:84fd46742dce4926" with GapFunctorToTypesImageMaps.vocabulary
