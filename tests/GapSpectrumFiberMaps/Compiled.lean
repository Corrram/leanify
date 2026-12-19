import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Affine fibers and residue fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectrumFiberMaps/article.tex --lean tests/GapSpectrumFiberMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectrumFiberMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectrumFiberMaps "article.tex" "fnv1a64:848983c1d3144d1a" with GapSpectrumFiberMaps.vocabulary
