import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descending a derivation to a quotient.
Regenerate the pin with

    lake exe leanify prepare tests/GapDescentDerivations/article.tex --lean tests/GapDescentDerivations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDescentDerivations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDescentDerivations "article.tex" "fnv1a64:5c62c9c49373f308" with GapDescentDerivations.vocabulary
