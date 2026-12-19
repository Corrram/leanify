import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a graded differential.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedDifferentialComponents/article.tex --lean tests/GapGradedDifferentialComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedDifferentialComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedDifferentialComponents "article.tex" "fnv1a64:4d9fb8eaa471f7ae" with GapGradedDifferentialComponents.vocabulary
