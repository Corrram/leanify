import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and actions of Ore fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapOreFractionProducts/article.tex --lean tests/GapOreFractionProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOreFractionProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOreFractionProducts "article.tex" "fnv1a64:c8bc3f32d0f0d9df" with GapOreFractionProducts.vocabulary
