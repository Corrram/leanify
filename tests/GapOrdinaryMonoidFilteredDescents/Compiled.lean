import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filtered colimits of monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrdinaryMonoidFilteredDescents/article.tex --lean tests/GapOrdinaryMonoidFilteredDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrdinaryMonoidFilteredDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrdinaryMonoidFilteredDescents "article.tex" "fnv1a64:74470fd6dfce468b" with GapOrdinaryMonoidFilteredDescents.vocabulary
