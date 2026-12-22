import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity comparison for restricted slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedOverIdentityComparisons/article.tex --lean tests/GapRestrictedOverIdentityComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedOverIdentityComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedOverIdentityComparisons "article.tex" "fnv1a64:a09ef24c0369625b" with GapRestrictedOverIdentityComparisons.vocabulary
