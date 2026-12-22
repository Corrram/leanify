import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invariant subsets, fractions and valuations.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuedData/article.tex --lean tests/GapValuedData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuedData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuedData "article.tex" "fnv1a64:7b2eed402359685c" with GapValuedData.vocabulary
