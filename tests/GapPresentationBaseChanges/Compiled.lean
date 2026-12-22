import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalar extension of presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentationBaseChanges/article.tex --lean tests/GapPresentationBaseChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentationBaseChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentationBaseChanges "article.tex" "fnv1a64:8aabcbe029fd3777" with GapPresentationBaseChanges.vocabulary
