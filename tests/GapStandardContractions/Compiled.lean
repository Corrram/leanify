import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Contracting the standard resolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapStandardContractions/article.tex --lean tests/GapStandardContractions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStandardContractions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStandardContractions "article.tex" "fnv1a64:afa9ce730e04c75e" with GapStandardContractions.vocabulary
