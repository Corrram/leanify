import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Logarithm adjunctions at exact powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointIntegerPowers/article.tex --lean tests/GapAdjointIntegerPowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointIntegerPowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointIntegerPowers "article.tex" "fnv1a64:19463afec5c99d46" with GapAdjointIntegerPowers.vocabulary
