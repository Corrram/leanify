import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two isomorphisms induced by an isomorphism of adjunctions.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointBicategoryIsoComponents/article.tex --lean tests/GapAdjointBicategoryIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointBicategoryIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointBicategoryIsoComponents "article.tex" "fnv1a64:9ed00dcdb0093abe" with GapAdjointBicategoryIsoComponents.vocabulary
