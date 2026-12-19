import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An isomorphism of squares has the prescribed components.
Regenerate the pin with

    lake exe leanify prepare tests/GapCospanSquareIsomorphisms/article.tex --lean tests/GapCospanSquareIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCospanSquareIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCospanSquareIsomorphisms "article.tex" "fnv1a64:749de7266dbccdc7" with GapCospanSquareIsomorphisms.vocabulary
