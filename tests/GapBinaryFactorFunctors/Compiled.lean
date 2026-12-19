import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and coproducts with a fixed object.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryFactorFunctors/article.tex --lean tests/GapBinaryFactorFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryFactorFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryFactorFunctors "article.tex" "fnv1a64:cde8d5ccbfe3425f" with GapBinaryFactorFunctors.vocabulary
