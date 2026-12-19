import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison maps in degree zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapZerothDerivedMaps/article.tex --lean tests/GapZerothDerivedMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZerothDerivedMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZerothDerivedMaps "article.tex" "fnv1a64:a16a4e752f9a8710" with GapZerothDerivedMaps.vocabulary
