import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strong separation for a presheaf on a hypercover.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongHypercoverSeparation/article.tex --lean tests/GapStrongHypercoverSeparation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongHypercoverSeparation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongHypercoverSeparation "article.tex" "fnv1a64:cf3ace2a0bee6fea" with GapStrongHypercoverSeparation.vocabulary
