import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conjugacy classes of Galois restrictions.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbsoluteRestrictionClasses/article.tex --lean tests/GapAbsoluteRestrictionClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbsoluteRestrictionClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbsoluteRestrictionClasses "article.tex" "fnv1a64:e541d8f9dc7ac8b5" with GapAbsoluteRestrictionClasses.vocabulary
