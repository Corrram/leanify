import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite sums and products on tails.
Regenerate the pin with

    lake exe leanify prepare tests/GapHindmanStreams/article.tex --lean tests/GapHindmanStreams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHindmanStreams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHindmanStreams "article.tex" "fnv1a64:c669d9cf4ecee8f9" with GapHindmanStreams.vocabulary
