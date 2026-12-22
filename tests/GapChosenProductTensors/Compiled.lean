import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensoring two identities using chosen products.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenProductTensors/article.tex --lean tests/GapChosenProductTensors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenProductTensors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenProductTensors "article.tex" "fnv1a64:9fe98f7bbf2038e6" with GapChosenProductTensors.vocabulary
