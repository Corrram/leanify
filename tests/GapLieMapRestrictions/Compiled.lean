import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restrictions of adjoint module maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieMapRestrictions/article.tex --lean tests/GapLieMapRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieMapRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieMapRestrictions "article.tex" "fnv1a64:a2fc841389d09ff3" with GapLieMapRestrictions.vocabulary
