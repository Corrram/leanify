import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting a binary bicone.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappedBinaryBicones/article.tex --lean tests/GapMappedBinaryBicones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappedBinaryBicones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappedBinaryBicones "article.tex" "fnv1a64:402f0ad3c7db6f7b" with GapMappedBinaryBicones.vocabulary
