import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products with initial objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictInitialProducts/article.tex --lean tests/GapStrictInitialProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictInitialProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictInitialProducts "article.tex" "fnv1a64:5763405ac9756d18" with GapStrictInitialProducts.vocabulary
