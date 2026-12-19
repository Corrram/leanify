import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The locally constant sheaf adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalConstantAdjunctions/article.tex --lean tests/GapLocalConstantAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalConstantAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalConstantAdjunctions "article.tex" "fnv1a64:65f2f64392b72cc8" with GapLocalConstantAdjunctions.vocabulary
