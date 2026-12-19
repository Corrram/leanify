import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Torsion orbits in the fundamental cone.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeAssociateOrbits/article.tex --lean tests/GapConeAssociateOrbits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeAssociateOrbits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeAssociateOrbits "article.tex" "fnv1a64:28bfd94ebae83ac8" with GapConeAssociateOrbits.vocabulary
