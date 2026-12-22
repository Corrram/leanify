import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cylinder homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainCylinderHomotopies/article.tex --lean tests/GapCochainCylinderHomotopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainCylinderHomotopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainCylinderHomotopies "article.tex" "fnv1a64:41e73948a241833a" with GapCochainCylinderHomotopies.vocabulary
