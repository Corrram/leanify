import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representatives of filtered colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrpCatFilteredRepresentatives/article.tex --lean tests/GapGrpCatFilteredRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrpCatFilteredRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrpCatFilteredRepresentatives "article.tex" "fnv1a64:88e0989cca51d3be" with GapGrpCatFilteredRepresentatives.vocabulary
