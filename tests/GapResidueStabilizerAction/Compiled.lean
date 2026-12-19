import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action of the stabilizer on fraction fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapResidueStabilizerAction/article.tex --lean tests/GapResidueStabilizerAction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResidueStabilizerAction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResidueStabilizerAction "article.tex" "fnv1a64:b192a61b717b444b" with GapResidueStabilizerAction.vocabulary
