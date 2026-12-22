import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The global sections adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectrumAdjunctionMaps/article.tex --lean tests/GapSpectrumAdjunctionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectrumAdjunctionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectrumAdjunctionMaps "article.tex" "fnv1a64:d581811a5033efb3" with GapSpectrumAdjunctionMaps.vocabulary
