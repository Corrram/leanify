import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Laurent series and the completed rational function field.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaurentCompletionModels/article.tex --lean tests/GapLaurentCompletionModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaurentCompletionModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaurentCompletionModels "article.tex" "fnv1a64:64c7e8e10b6a49b0" with GapLaurentCompletionModels.vocabulary
