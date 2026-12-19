import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through a filtered intermediate category.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredIntermediateValues/article.tex --lean tests/GapFilteredIntermediateValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredIntermediateValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredIntermediateValues "article.tex" "fnv1a64:ce507f4d80b1f54e" with GapFilteredIntermediateValues.vocabulary
