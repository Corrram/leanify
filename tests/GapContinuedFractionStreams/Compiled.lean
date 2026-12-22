import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Continuants and partial coefficient lists.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuedFractionStreams/article.tex --lean tests/GapContinuedFractionStreams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuedFractionStreams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuedFractionStreams "article.tex" "fnv1a64:3fbdeb4702a2e8e4" with GapContinuedFractionStreams.vocabulary
