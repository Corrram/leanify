import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and generation of congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddCongruenceProducts/article.tex --lean tests/GapAddCongruenceProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddCongruenceProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddCongruenceProducts "article.tex" "fnv1a64:235cf01a52cf1da3" with GapAddCongruenceProducts.vocabulary
