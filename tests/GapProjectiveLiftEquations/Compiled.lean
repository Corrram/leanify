import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homotopies between lifts to projective resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveLiftEquations/article.tex --lean tests/GapProjectiveLiftEquations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveLiftEquations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveLiftEquations "article.tex" "fnv1a64:13dda5fbc5eac9b5" with GapProjectiveLiftEquations.vocabulary
