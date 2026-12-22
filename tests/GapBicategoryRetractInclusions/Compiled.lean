import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping the inclusions of a retract square.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryRetractInclusions/article.tex --lean tests/GapBicategoryRetractInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryRetractInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryRetractInclusions "article.tex" "fnv1a64:02df4343908702f6" with GapBicategoryRetractInclusions.vocabulary
