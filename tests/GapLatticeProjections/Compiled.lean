import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subsets and maps of lattices.
Regenerate the pin with

    lake exe leanify prepare tests/GapLatticeProjections/article.tex --lean tests/GapLatticeProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLatticeProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLatticeProjections "article.tex" "fnv1a64:63429417e5886702" with GapLatticeProjections.vocabulary
