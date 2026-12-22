import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two descriptions of a cylinder component.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverCylinderObjects/article.tex --lean tests/GapHypercoverCylinderObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverCylinderObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverCylinderObjects "article.tex" "fnv1a64:b34486e68613b9f7" with GapHypercoverCylinderObjects.vocabulary
