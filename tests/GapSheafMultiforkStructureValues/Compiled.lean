import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Agreement of the limit structures on a sheaf multifork.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafMultiforkStructureValues/article.tex --lean tests/GapSheafMultiforkStructureValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafMultiforkStructureValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafMultiforkStructureValues "article.tex" "fnv1a64:6fea05f003cbd253" with GapSheafMultiforkStructureValues.vocabulary
