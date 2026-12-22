import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products from finite places.
Regenerate the pin with

    lake exe leanify prepare tests/GapFinitePlaceProducts/article.tex --lean tests/GapFinitePlaceProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFinitePlaceProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFinitePlaceProducts "article.tex" "fnv1a64:1334fb17cc79f8b4" with GapFinitePlaceProducts.vocabulary
