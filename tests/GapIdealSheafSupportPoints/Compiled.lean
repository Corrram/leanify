import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Points of the support lie in the zero locus on every affine open.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealSheafSupportPoints/article.tex --lean tests/GapIdealSheafSupportPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealSheafSupportPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealSheafSupportPoints "article.tex" "fnv1a64:6462401f41b5da19" with GapIdealSheafSupportPoints.vocabulary
