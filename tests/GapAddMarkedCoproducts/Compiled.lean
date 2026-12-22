import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport in coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddMarkedCoproducts/article.tex --lean tests/GapAddMarkedCoproducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddMarkedCoproducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddMarkedCoproducts "article.tex" "fnv1a64:cf1e467a2ea0f444" with GapAddMarkedCoproducts.vocabulary
