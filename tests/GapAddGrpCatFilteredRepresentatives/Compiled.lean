import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representatives of filtered colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddGrpCatFilteredRepresentatives/article.tex --lean tests/GapAddGrpCatFilteredRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddGrpCatFilteredRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddGrpCatFilteredRepresentatives "article.tex" "fnv1a64:c6e42e993921cbea" with GapAddGrpCatFilteredRepresentatives.vocabulary
