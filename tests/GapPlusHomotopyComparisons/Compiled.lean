import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bounded below homotopy comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapPlusHomotopyComparisons/article.tex --lean tests/GapPlusHomotopyComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPlusHomotopyComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPlusHomotopyComparisons "article.tex" "fnv1a64:1a714ccfc71e7cb6" with GapPlusHomotopyComparisons.vocabulary
