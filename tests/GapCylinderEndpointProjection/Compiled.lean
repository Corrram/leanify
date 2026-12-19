import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The second endpoint identity for a cylinder.
Regenerate the pin with

    lake exe leanify prepare tests/GapCylinderEndpointProjection/article.tex --lean tests/GapCylinderEndpointProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCylinderEndpointProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCylinderEndpointProjection "article.tex" "fnv1a64:6b32f222b1e1a145" with GapCylinderEndpointProjection.vocabulary
