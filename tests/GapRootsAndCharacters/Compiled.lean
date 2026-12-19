import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Roots of unity and cyclic characters.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootsAndCharacters/article.tex --lean tests/GapRootsAndCharacters/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootsAndCharacters.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootsAndCharacters "article.tex" "fnv1a64:65ca93c0ab8bf27b" with GapRootsAndCharacters.vocabulary
