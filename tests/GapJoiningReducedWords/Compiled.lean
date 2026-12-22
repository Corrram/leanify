import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Concatenating reduced words.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoiningReducedWords/article.tex --lean tests/GapJoiningReducedWords/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoiningReducedWords.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoiningReducedWords "article.tex" "fnv1a64:c99dc5796456ed85" with GapJoiningReducedWords.vocabulary
