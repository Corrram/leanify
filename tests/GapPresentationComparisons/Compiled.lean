import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal comparisons for presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentationComparisons/article.tex --lean tests/GapPresentationComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentationComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentationComparisons "article.tex" "fnv1a64:2bdd63bb12c642c7" with GapPresentationComparisons.vocabulary
