import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homotopies on extended complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedHomotopyComparisons/article.tex --lean tests/GapExtendedHomotopyComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedHomotopyComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedHomotopyComparisons "article.tex" "fnv1a64:989da728966763c1" with GapExtendedHomotopyComparisons.vocabulary
