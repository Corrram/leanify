import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions on sets of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivariantHomActions/article.tex --lean tests/GapEquivariantHomActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivariantHomActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivariantHomActions "article.tex" "fnv1a64:1802a416da9b0a15" with GapEquivariantHomActions.vocabulary
