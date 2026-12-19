import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Residue fields at prime ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapResidueFieldUniversalMaps/article.tex --lean tests/GapResidueFieldUniversalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResidueFieldUniversalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResidueFieldUniversalMaps "article.tex" "fnv1a64:3529e7f33510625e" with GapResidueFieldUniversalMaps.vocabulary
