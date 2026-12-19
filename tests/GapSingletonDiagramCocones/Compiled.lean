import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Connectedness and the singleton diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingletonDiagramCocones/article.tex --lean tests/GapSingletonDiagramCocones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingletonDiagramCocones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingletonDiagramCocones "article.tex" "fnv1a64:8738f82a45cce5d1" with GapSingletonDiagramCocones.vocabulary
