import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Binary machine control.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryControlData/article.tex --lean tests/GapBinaryControlData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryControlData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryControlData "article.tex" "fnv1a64:0243cde1208af1d0" with GapBinaryControlData.vocabulary
