import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of the underlying arrow diagram of a spectral object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralArrowDiagram/article.tex --lean tests/GapSpectralArrowDiagram/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralArrowDiagram.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralArrowDiagram "article.tex" "fnv1a64:510d92de5bb9cd81" with GapSpectralArrowDiagram.vocabulary
