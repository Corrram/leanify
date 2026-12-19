import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a basis by linear disjointness.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointBases/article.tex --lean tests/GapDisjointBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointBases "article.tex" "fnv1a64:f354e3bd93b7784e" with GapDisjointBases.vocabulary
