import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverses of equivariant semiring maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivariantSemiringInverses/article.tex --lean tests/GapEquivariantSemiringInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivariantSemiringInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivariantSemiringInverses "article.tex" "fnv1a64:f3ee5a6ad975cee1" with GapEquivariantSemiringInverses.vocabulary
