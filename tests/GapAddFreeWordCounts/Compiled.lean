import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Letters and counts of words.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddFreeWordCounts/article.tex --lean tests/GapAddFreeWordCounts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddFreeWordCounts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddFreeWordCounts "article.tex" "fnv1a64:36985d4b21d8df21" with GapAddFreeWordCounts.vocabulary
