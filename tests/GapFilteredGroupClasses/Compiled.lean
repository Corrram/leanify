import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Classes in filtered colimits of groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredGroupClasses/article.tex --lean tests/GapFilteredGroupClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredGroupClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredGroupClasses "article.tex" "fnv1a64:c07f089731a45da4" with GapFilteredGroupClasses.vocabulary
