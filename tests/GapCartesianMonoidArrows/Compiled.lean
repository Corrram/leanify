import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products of monoid homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianMonoidArrows/article.tex --lean tests/GapCartesianMonoidArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianMonoidArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianMonoidArrows "article.tex" "fnv1a64:6b5aa9452b94f3b3" with GapCartesianMonoidArrows.vocabulary
