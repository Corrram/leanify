import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent of endomorphisms through ring quotients.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedQuotientLifts/article.tex --lean tests/GapMarkedQuotientLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedQuotientLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedQuotientLifts "article.tex" "fnv1a64:ca2260174e29d286" with GapMarkedQuotientLifts.vocabulary
