import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensoring a linear kernel.
Regenerate the pin with

    lake exe leanify prepare tests/GapFlatKerTensors/article.tex --lean tests/GapFlatKerTensors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFlatKerTensors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFlatKerTensors "article.tex" "fnv1a64:748b3b4e079f3b2c" with GapFlatKerTensors.vocabulary
