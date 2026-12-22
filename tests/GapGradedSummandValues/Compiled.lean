import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The summand inclusion at a matching degree.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedSummandValues/article.tex --lean tests/GapGradedSummandValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedSummandValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedSummandValues "article.tex" "fnv1a64:3f34fbf6d9472cc5" with GapGradedSummandValues.vocabulary
