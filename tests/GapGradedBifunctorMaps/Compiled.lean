import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of maps of graded bifunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedBifunctorMaps/article.tex --lean tests/GapGradedBifunctorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedBifunctorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedBifunctorMaps "article.tex" "fnv1a64:1cd14e75293b611b" with GapGradedBifunctorMaps.vocabulary
