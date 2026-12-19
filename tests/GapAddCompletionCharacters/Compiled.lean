import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Characters of group completions.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddCompletionCharacters/article.tex --lean tests/GapAddCompletionCharacters/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddCompletionCharacters.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddCompletionCharacters "article.tex" "fnv1a64:87429da93e7b6f43" with GapAddCompletionCharacters.vocabulary
