import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullback fibers and entrywise maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapBundleAndMatrixCoordinates/article.tex --lean tests/GapBundleAndMatrixCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBundleAndMatrixCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBundleAndMatrixCoordinates "article.tex" "fnv1a64:70420aae2574a543" with GapBundleAndMatrixCoordinates.vocabulary
