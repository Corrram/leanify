import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a right derived transformation in the homotopy category.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightDerivedHomotopyComponents/article.tex --lean tests/GapRightDerivedHomotopyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightDerivedHomotopyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightDerivedHomotopyComponents "article.tex" "fnv1a64:bc22805388414040" with GapRightDerivedHomotopyComponents.vocabulary
