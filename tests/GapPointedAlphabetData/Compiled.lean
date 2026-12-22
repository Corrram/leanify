import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps of alphabets with blanks.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointedAlphabetData/article.tex --lean tests/GapPointedAlphabetData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointedAlphabetData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointedAlphabetData "article.tex" "fnv1a64:6f2cc65aa2491ee7" with GapPointedAlphabetData.vocabulary
