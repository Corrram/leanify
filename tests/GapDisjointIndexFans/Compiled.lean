import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Combining disjoint families.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointIndexFans/article.tex --lean tests/GapDisjointIndexFans/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointIndexFans.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointIndexFans "article.tex" "fnv1a64:fa686f70293c6194" with GapDisjointIndexFans.vocabulary
