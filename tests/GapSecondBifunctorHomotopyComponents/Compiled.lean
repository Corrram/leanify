import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homotopies in the second variable.
Regenerate the pin with

    lake exe leanify prepare tests/GapSecondBifunctorHomotopyComponents/article.tex --lean tests/GapSecondBifunctorHomotopyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSecondBifunctorHomotopyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSecondBifunctorHomotopyComponents "article.tex" "fnv1a64:447b3bef819932b2" with GapSecondBifunctorHomotopyComponents.vocabulary
