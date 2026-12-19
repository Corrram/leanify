import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intersections of distinct summands.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointIndexedSummands/article.tex --lean tests/GapDisjointIndexedSummands/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointIndexedSummands.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointIndexedSummands "article.tex" "fnv1a64:db889dcf6f4915c1" with GapDisjointIndexedSummands.vocabulary
