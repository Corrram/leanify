import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear maps on coinvariants.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoinvariantMaps/article.tex --lean tests/GapCoinvariantMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoinvariantMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoinvariantMaps "article.tex" "fnv1a64:f2bfb66e7ae36cff" with GapCoinvariantMaps.vocabulary
