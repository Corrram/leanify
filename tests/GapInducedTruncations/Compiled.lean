import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a t-structure.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedTruncations/article.tex --lean tests/GapInducedTruncations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedTruncations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedTruncations "article.tex" "fnv1a64:d351ee857ffe6e09" with GapInducedTruncations.vocabulary
