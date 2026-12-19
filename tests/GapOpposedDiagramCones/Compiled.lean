import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing the legs of a cone.
Regenerate the pin with

    lake exe leanify prepare tests/GapOpposedDiagramCones/article.tex --lean tests/GapOpposedDiagramCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOpposedDiagramCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOpposedDiagramCones "article.tex" "fnv1a64:a03ce691828904c6" with GapOpposedDiagramCones.vocabulary
