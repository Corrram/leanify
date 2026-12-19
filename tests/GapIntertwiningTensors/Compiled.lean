import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products of intertwining maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntertwiningTensors/article.tex --lean tests/GapIntertwiningTensors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntertwiningTensors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntertwiningTensors "article.tex" "fnv1a64:a2d4e953e1e7a110" with GapIntertwiningTensors.vocabulary
