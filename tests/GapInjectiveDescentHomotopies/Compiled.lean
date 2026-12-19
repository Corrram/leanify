import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homotopies of descents.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveDescentHomotopies/article.tex --lean tests/GapInjectiveDescentHomotopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveDescentHomotopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveDescentHomotopies "article.tex" "fnv1a64:ece598b2666a2784" with GapInjectiveDescentHomotopies.vocabulary
