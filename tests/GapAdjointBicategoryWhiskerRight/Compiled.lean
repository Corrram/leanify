import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left adjoint component after right whiskering.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointBicategoryWhiskerRight/article.tex --lean tests/GapAdjointBicategoryWhiskerRight/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointBicategoryWhiskerRight.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointBicategoryWhiskerRight "article.tex" "fnv1a64:d5e8b1f1e33a6aca" with GapAdjointBicategoryWhiskerRight.vocabulary
