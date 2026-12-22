import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal property of HNN extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapHNNUniversalMaps/article.tex --lean tests/GapHNNUniversalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHNNUniversalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHNNUniversalMaps "article.tex" "fnv1a64:7f5a8fb9555c4897" with GapHNNUniversalMaps.vocabulary
