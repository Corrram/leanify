import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projective maps from graded maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedSchemeMaps/article.tex --lean tests/GapGradedSchemeMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedSchemeMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedSchemeMaps "article.tex" "fnv1a64:c3fa884d44085847" with GapGradedSchemeMaps.vocabulary
