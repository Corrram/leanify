import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport along an algebra automorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingQuotientTransport/article.tex --lean tests/GapRingQuotientTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingQuotientTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingQuotientTransport "article.tex" "fnv1a64:c84940ed74fc8fa2" with GapRingQuotientTransport.vocabulary
