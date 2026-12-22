import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of graded bifunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedBifunctors/article.tex --lean tests/GapGradedBifunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedBifunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedBifunctors "article.tex" "fnv1a64:a0db768c33bf7c8a" with GapGradedBifunctors.vocabulary
