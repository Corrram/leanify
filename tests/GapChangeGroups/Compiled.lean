import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality under change of groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapChangeGroups/article.tex --lean tests/GapChangeGroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChangeGroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChangeGroups "article.tex" "fnv1a64:131d42f8b0e31070" with GapChangeGroups.vocabulary
