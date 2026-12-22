import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a left derived transformation in the homotopy category.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftDerivedHomotopyComponents/article.tex --lean tests/GapLeftDerivedHomotopyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftDerivedHomotopyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftDerivedHomotopyComponents "article.tex" "fnv1a64:c28681de4c60a35a" with GapLeftDerivedHomotopyComponents.vocabulary
