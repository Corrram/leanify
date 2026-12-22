import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport along equivalent valuations.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationValueTransport/article.tex --lean tests/GapValuationValueTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationValueTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationValueTransport "article.tex" "fnv1a64:206567a9e4df1641" with GapValuationValueTransport.vocabulary
