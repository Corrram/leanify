import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pair submonoids for group completions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupCompletionPairs/article.tex --lean tests/GapGroupCompletionPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupCompletionPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupCompletionPairs "article.tex" "fnv1a64:2d3cf483edb10067" with GapGroupCompletionPairs.vocabulary
