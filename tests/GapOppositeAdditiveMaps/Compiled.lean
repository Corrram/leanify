import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Opposite morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeAdditiveMaps/article.tex --lean tests/GapOppositeAdditiveMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeAdditiveMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeAdditiveMaps "article.tex" "fnv1a64:72f27ae37dbc50f3" with GapOppositeAdditiveMaps.vocabulary
