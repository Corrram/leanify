import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Terms of differential graded objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedGradedDifferentials/article.tex --lean tests/GapMarkedGradedDifferentials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedGradedDifferentials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedGradedDifferentials "article.tex" "fnv1a64:d5d654a6785d3c0a" with GapMarkedGradedDifferentials.vocabulary
