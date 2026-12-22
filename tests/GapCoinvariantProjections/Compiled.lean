import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coinvariants under a normal subgroup.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoinvariantProjections/article.tex --lean tests/GapCoinvariantProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoinvariantProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoinvariantProjections "article.tex" "fnv1a64:bd96eabb0c6ec502" with GapCoinvariantProjections.vocabulary
