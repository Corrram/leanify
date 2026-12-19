import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reducts of Boolean algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapBooleanLatticeReducts/article.tex --lean tests/GapBooleanLatticeReducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBooleanLatticeReducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBooleanLatticeReducts "article.tex" "fnv1a64:f8c1ad856f7bce83" with GapBooleanLatticeReducts.vocabulary
