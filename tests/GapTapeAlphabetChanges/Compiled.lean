import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the tape alphabet.
Regenerate the pin with

    lake exe leanify prepare tests/GapTapeAlphabetChanges/article.tex --lean tests/GapTapeAlphabetChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTapeAlphabetChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTapeAlphabetChanges "article.tex" "fnv1a64:157e7c45191e4bac" with GapTapeAlphabetChanges.vocabulary
