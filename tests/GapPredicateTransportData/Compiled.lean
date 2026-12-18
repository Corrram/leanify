import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport across equivalent predicates.
Regenerate the pin with

    lake exe leanify prepare tests/GapPredicateTransportData/article.tex --lean tests/GapPredicateTransportData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPredicateTransportData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPredicateTransportData "article.tex" "fnv1a64:8a5f8b395c2606e4" with GapPredicateTransportData.vocabulary
