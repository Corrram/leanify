import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverses of equivariant bijections.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivariantInverses/article.tex --lean tests/GapEquivariantInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivariantInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivariantInverses "article.tex" "fnv1a64:fa5398db6115667f" with GapEquivariantInverses.vocabulary
