import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coding tape symbols.
Regenerate the pin with

    lake exe leanify prepare tests/GapTapeAlphabetData/article.tex --lean tests/GapTapeAlphabetData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTapeAlphabetData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTapeAlphabetData "article.tex" "fnv1a64:7225d8a8353c38dc" with GapTapeAlphabetData.vocabulary
