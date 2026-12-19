import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projecting from the product of groups with zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitProductProjections/article.tex --lean tests/GapUnitProductProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitProductProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitProductProjections "article.tex" "fnv1a64:de7dc96c5d1c6d72" with GapUnitProductProjections.vocabulary
