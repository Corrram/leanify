import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Stable letters and normal forms.
Regenerate the pin with

    lake exe leanify prepare tests/GapStableLetterActions/article.tex --lean tests/GapStableLetterActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStableLetterActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStableLetterActions "article.tex" "fnv1a64:02132e74d3b2eef4" with GapStableLetterActions.vocabulary
