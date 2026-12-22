import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the indices of an overlap.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverIndexTransport/article.tex --lean tests/GapHypercoverIndexTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverIndexTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverIndexTransport "article.tex" "fnv1a64:f3f4465032a4da33" with GapHypercoverIndexTransport.vocabulary
