import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Boolean ring and algebra maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapBooleanMapCorrespondence/article.tex --lean tests/GapBooleanMapCorrespondence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBooleanMapCorrespondence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBooleanMapCorrespondence "article.tex" "fnv1a64:e013567c442f3482" with GapBooleanMapCorrespondence.vocabulary
