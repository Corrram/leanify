import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): First matches and nonempty recursion.
Regenerate the pin with

    lake exe leanify prepare tests/GapListExtractions/article.tex --lean tests/GapListExtractions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapListExtractions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapListExtractions "article.tex" "fnv1a64:20ec260d16ff5b98" with GapListExtractions.vocabulary
