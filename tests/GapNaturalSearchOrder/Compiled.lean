import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Well founded search and comparison strengths.
Regenerate the pin with

    lake exe leanify prepare tests/GapNaturalSearchOrder/article.tex --lean tests/GapNaturalSearchOrder/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNaturalSearchOrder.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNaturalSearchOrder "article.tex" "fnv1a64:59c9b0e0ef8cbf3e" with GapNaturalSearchOrder.vocabulary
