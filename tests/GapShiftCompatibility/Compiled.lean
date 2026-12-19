import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutation with shifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftCompatibility/article.tex --lean tests/GapShiftCompatibility/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftCompatibility.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftCompatibility "article.tex" "fnv1a64:279d266c867265e7" with GapShiftCompatibility.vocabulary
