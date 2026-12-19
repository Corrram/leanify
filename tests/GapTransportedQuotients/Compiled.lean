import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting quotient relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedQuotients/article.tex --lean tests/GapTransportedQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedQuotients "article.tex" "fnv1a64:b8feadc4fe515552" with GapTransportedQuotients.vocabulary
