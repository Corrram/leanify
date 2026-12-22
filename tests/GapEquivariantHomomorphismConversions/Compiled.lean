import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling equivariant maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivariantHomomorphismConversions/article.tex --lean tests/GapEquivariantHomomorphismConversions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivariantHomomorphismConversions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivariantHomomorphismConversions "article.tex" "fnv1a64:82a7ff675cdc5480" with GapEquivariantHomomorphismConversions.vocabulary
