import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivariant tensor evaluations.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivariantLieTensors/article.tex --lean tests/GapEquivariantLieTensors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivariantLieTensors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivariantLieTensors "article.tex" "fnv1a64:8c53046be2dc7ab2" with GapEquivariantLieTensors.vocabulary
