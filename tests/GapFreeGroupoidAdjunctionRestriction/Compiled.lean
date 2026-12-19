import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposition along the free groupoid adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidAdjunctionRestriction/article.tex --lean tests/GapFreeGroupoidAdjunctionRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidAdjunctionRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidAdjunctionRestriction "article.tex" "fnv1a64:4ff7f0e0dbcf6db3" with GapFreeGroupoidAdjunctionRestriction.vocabulary
