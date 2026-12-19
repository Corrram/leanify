import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the restriction from global sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafGlobalRestrictionValues/article.tex --lean tests/GapSheafGlobalRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafGlobalRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafGlobalRestrictionValues "article.tex" "fnv1a64:13f701dc8bb46382" with GapSheafGlobalRestrictionValues.vocabulary
