import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exchanging the two descriptions of a factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoSquareFactorizationExchange/article.tex --lean tests/GapTwoSquareFactorizationExchange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoSquareFactorizationExchange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoSquareFactorizationExchange "article.tex" "fnv1a64:a948b5d0363cbf26" with GapTwoSquareFactorizationExchange.vocabulary
