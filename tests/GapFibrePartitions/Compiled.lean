import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fibres partition their domain.
Regenerate the pin with

    lake exe leanify prepare tests/GapFibrePartitions/article.tex --lean tests/GapFibrePartitions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFibrePartitions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFibrePartitions "article.tex" "fnv1a64:d887652323c6aa7c" with GapFibrePartitions.vocabulary
