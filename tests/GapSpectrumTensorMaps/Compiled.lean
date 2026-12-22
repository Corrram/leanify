import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor product spectra and specialization.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectrumTensorMaps/article.tex --lean tests/GapSpectrumTensorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectrumTensorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectrumTensorMaps "article.tex" "fnv1a64:1e800441e6dad512" with GapSpectrumTensorMaps.vocabulary
