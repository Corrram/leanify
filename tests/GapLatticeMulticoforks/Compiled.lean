import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cocones of a lattice diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapLatticeMulticoforks/article.tex --lean tests/GapLatticeMulticoforks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLatticeMulticoforks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLatticeMulticoforks "article.tex" "fnv1a64:f7e6b736137aa245" with GapLatticeMulticoforks.vocabulary
