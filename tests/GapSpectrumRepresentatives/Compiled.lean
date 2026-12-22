import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prime and maximal ideals as points.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectrumRepresentatives/article.tex --lean tests/GapSpectrumRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectrumRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectrumRepresentatives "article.tex" "fnv1a64:ccb06e1f46408ef9" with GapSpectrumRepresentatives.vocabulary
