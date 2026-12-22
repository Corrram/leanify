import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cylinder and path endpoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainCylinderEndpoints/article.tex --lean tests/GapCochainCylinderEndpoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainCylinderEndpoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainCylinderEndpoints "article.tex" "fnv1a64:2fb399721c8ae4d0" with GapCochainCylinderEndpoints.vocabulary
