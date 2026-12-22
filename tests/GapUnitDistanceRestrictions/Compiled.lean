import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit distance realizations of subgraphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitDistanceRestrictions/article.tex --lean tests/GapUnitDistanceRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitDistanceRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitDistanceRestrictions "article.tex" "fnv1a64:76ea191130219835" with GapUnitDistanceRestrictions.vocabulary
