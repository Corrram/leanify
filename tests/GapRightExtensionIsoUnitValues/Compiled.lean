import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse unit of the right extension transport equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensionIsoUnitValues/article.tex --lean tests/GapRightExtensionIsoUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensionIsoUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensionIsoUnitValues "article.tex" "fnv1a64:5125b3b13145be85" with GapRightExtensionIsoUnitValues.vocabulary
