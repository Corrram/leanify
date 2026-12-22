import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalars on short complex homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapShortHomotopyScalarMaps/article.tex --lean tests/GapShortHomotopyScalarMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShortHomotopyScalarMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShortHomotopyScalarMaps "article.tex" "fnv1a64:1c8e60add2448188" with GapShortHomotopyScalarMaps.vocabulary
