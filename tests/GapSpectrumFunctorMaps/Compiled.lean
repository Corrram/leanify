import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Spectra as spaces and sheafed spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectrumFunctorMaps/article.tex --lean tests/GapSpectrumFunctorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectrumFunctorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectrumFunctorMaps "article.tex" "fnv1a64:850fc01c74956242" with GapSpectrumFunctorMaps.vocabulary
