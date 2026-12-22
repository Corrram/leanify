import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Dependent and disjoint families of matroids.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointMatroidGrounds/article.tex --lean tests/GapDisjointMatroidGrounds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointMatroidGrounds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointMatroidGrounds "article.tex" "fnv1a64:d33b7405f4e3f077" with GapDisjointMatroidGrounds.vocabulary
