import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filtrations of valued rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationFiltrations/article.tex --lean tests/GapValuationFiltrations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationFiltrations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationFiltrations "article.tex" "fnv1a64:758fc8c9ca8b0054" with GapValuationFiltrations.vocabulary
