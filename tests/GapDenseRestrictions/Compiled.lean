import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restrictions of partially defined scheme morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseRestrictions/article.tex --lean tests/GapDenseRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseRestrictions "article.tex" "fnv1a64:dcd8cb3b2aa99b86" with GapDenseRestrictions.vocabulary
