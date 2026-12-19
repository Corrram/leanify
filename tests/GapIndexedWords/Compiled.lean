import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates and endpoints of words.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedWords/article.tex --lean tests/GapIndexedWords/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedWords.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedWords "article.tex" "fnv1a64:19bc1bb13a1cefc1" with GapIndexedWords.vocabulary
