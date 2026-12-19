import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting image factorizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapImageFactorTransport/article.tex --lean tests/GapImageFactorTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImageFactorTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImageFactorTransport "article.tex" "fnv1a64:2be5584b7d466d2c" with GapImageFactorTransport.vocabulary
