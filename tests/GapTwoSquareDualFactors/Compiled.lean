import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The opposite of a factorization over a two square.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoSquareDualFactors/article.tex --lean tests/GapTwoSquareDualFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoSquareDualFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoSquareDualFactors "article.tex" "fnv1a64:acfea9162b69f236" with GapTwoSquareDualFactors.vocabulary
