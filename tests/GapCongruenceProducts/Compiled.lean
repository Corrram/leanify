import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and generation of congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapCongruenceProducts/article.tex --lean tests/GapCongruenceProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCongruenceProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCongruenceProducts "article.tex" "fnv1a64:510466de025a2c89" with GapCongruenceProducts.vocabulary
