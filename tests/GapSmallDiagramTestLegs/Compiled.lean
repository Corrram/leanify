import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through small models.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallDiagramTestLegs/article.tex --lean tests/GapSmallDiagramTestLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallDiagramTestLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallDiagramTestLegs "article.tex" "fnv1a64:2f4569a35f1cab1c" with GapSmallDiagramTestLegs.vocabulary
