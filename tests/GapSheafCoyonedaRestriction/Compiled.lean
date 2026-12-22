import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting coyoneda along the inclusion of sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafCoyonedaRestriction/article.tex --lean tests/GapSheafCoyonedaRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafCoyonedaRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafCoyonedaRestriction "article.tex" "fnv1a64:466274bd3d343c8f" with GapSheafCoyonedaRestriction.vocabulary
