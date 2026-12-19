import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveExtClassComparisons/article.tex --lean tests/GapProjectiveExtClassComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveExtClassComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveExtClassComparisons "article.tex" "fnv1a64:d0aee454fe2ea580" with GapProjectiveExtClassComparisons.vocabulary
