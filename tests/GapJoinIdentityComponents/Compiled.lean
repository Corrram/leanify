import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity comparison for a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinIdentityComponents/article.tex --lean tests/GapJoinIdentityComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinIdentityComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinIdentityComponents "article.tex" "fnv1a64:40d2ff21b3e196d8" with GapJoinIdentityComponents.vocabulary
