import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identities at the vertices of a square.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareIdentityComponents/article.tex --lean tests/GapSquareIdentityComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareIdentityComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareIdentityComponents "article.tex" "fnv1a64:48f9c6fdc5227038" with GapSquareIdentityComponents.vocabulary
