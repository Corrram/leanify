import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Characters of group completions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulCompletionCharacters/article.tex --lean tests/GapMulCompletionCharacters/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulCompletionCharacters.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulCompletionCharacters "article.tex" "fnv1a64:9e76b962335f6751" with GapMulCompletionCharacters.vocabulary
