import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation by quaternion bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuaternionBasisLifts/article.tex --lean tests/GapQuaternionBasisLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuaternionBasisLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuaternionBasisLifts "article.tex" "fnv1a64:66f6550da4ac9896" with GapQuaternionBasisLifts.vocabulary
