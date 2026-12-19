import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion of a restriction to a member of a covering family.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalRestrictionInversion/article.tex --lean tests/GapLocalRestrictionInversion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalRestrictionInversion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalRestrictionInversion "article.tex" "fnv1a64:f9e0274b75d5e1fe" with GapLocalRestrictionInversion.vocabulary
