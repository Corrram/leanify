import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Yoneda sends a one-cell to postcomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalYonedaPostcomposition/article.tex --lean tests/GapBicategoricalYonedaPostcomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalYonedaPostcomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalYonedaPostcomposition "article.tex" "fnv1a64:2a583de0c4bef496" with GapBicategoricalYonedaPostcomposition.vocabulary
