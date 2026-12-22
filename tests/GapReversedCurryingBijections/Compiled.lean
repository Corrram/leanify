import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Currying with the second argument first.
Regenerate the pin with

    lake exe leanify prepare tests/GapReversedCurryingBijections/article.tex --lean tests/GapReversedCurryingBijections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReversedCurryingBijections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReversedCurryingBijections "article.tex" "fnv1a64:67fcdc8726536e0a" with GapReversedCurryingBijections.vocabulary
