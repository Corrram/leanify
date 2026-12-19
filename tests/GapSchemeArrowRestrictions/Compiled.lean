import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a scheme morphism twice.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeArrowRestrictions/article.tex --lean tests/GapSchemeArrowRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeArrowRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeArrowRestrictions "article.tex" "fnv1a64:407dc61ddd1cac50" with GapSchemeArrowRestrictions.vocabulary
