import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cycles, opcycles and homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyPresentations/article.tex --lean tests/GapHomologyPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyPresentations "article.tex" "fnv1a64:5767b52df9ff1449" with GapHomologyPresentations.vocabulary
