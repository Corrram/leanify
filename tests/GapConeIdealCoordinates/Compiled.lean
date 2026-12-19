import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ideal points in the fundamental cone.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeIdealCoordinates/article.tex --lean tests/GapConeIdealCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeIdealCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeIdealCoordinates "article.tex" "fnv1a64:b74a273ce58a1271" with GapConeIdealCoordinates.vocabulary
