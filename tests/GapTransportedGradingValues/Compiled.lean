import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a transported grading.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedGradingValues/article.tex --lean tests/GapTransportedGradingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedGradingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedGradingValues "article.tex" "fnv1a64:65b55cf1e292bb75" with GapTransportedGradingValues.vocabulary
