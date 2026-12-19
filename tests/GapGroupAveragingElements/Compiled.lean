import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The averaging element of a finite group.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupAveragingElements/article.tex --lean tests/GapGroupAveragingElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupAveragingElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupAveragingElements "article.tex" "fnv1a64:a27b8887f3cf09c3" with GapGroupAveragingElements.vocabulary
