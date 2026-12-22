import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finitely supported families of coinvariants.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoinvariantFamilies/article.tex --lean tests/GapCoinvariantFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoinvariantFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoinvariantFamilies "article.tex" "fnv1a64:0994a87c0fc92e6c" with GapCoinvariantFamilies.vocabulary
