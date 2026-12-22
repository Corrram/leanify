import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scaling and reversing homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapScaledHomotopyComponents/article.tex --lean tests/GapScaledHomotopyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapScaledHomotopyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapScaledHomotopyComponents "article.tex" "fnv1a64:357cfacecd06f180" with GapScaledHomotopyComponents.vocabulary
