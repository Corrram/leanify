import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying maps of a diagram of comonoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonoidalDiagramArrows/article.tex --lean tests/GapComonoidalDiagramArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonoidalDiagramArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonoidalDiagramArrows "article.tex" "fnv1a64:f81a94c25cc82baa" with GapComonoidalDiagramArrows.vocabulary
