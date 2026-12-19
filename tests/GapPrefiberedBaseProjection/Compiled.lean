import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a chosen cartesian lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrefiberedBaseProjection/article.tex --lean tests/GapPrefiberedBaseProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrefiberedBaseProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrefiberedBaseProjection "article.tex" "fnv1a64:442fb71b969559f8" with GapPrefiberedBaseProjection.vocabulary
