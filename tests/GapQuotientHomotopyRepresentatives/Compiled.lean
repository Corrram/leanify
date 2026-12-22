import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representatives in the homotopy category.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientHomotopyRepresentatives/article.tex --lean tests/GapQuotientHomotopyRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientHomotopyRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientHomotopyRepresentatives "article.tex" "fnv1a64:c334575fc285f1e8" with GapQuotientHomotopyRepresentatives.vocabulary
