import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping pseudoelements.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroPseudoelementMaps/article.tex --lean tests/GapZeroPseudoelementMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroPseudoelementMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroPseudoelementMaps "article.tex" "fnv1a64:c0008b79e5b7d743" with GapZeroPseudoelementMaps.vocabulary
