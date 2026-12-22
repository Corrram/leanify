import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in a composite of two morphism properties.
Regenerate the pin with

    lake exe leanify prepare tests/GapMorphismPropertyCompositionCriteria/article.tex --lean tests/GapMorphismPropertyCompositionCriteria/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMorphismPropertyCompositionCriteria.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMorphismPropertyCompositionCriteria "article.tex" "fnv1a64:b54ad9a34741c118" with GapMorphismPropertyCompositionCriteria.vocabulary
