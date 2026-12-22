import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representing elements of diagram fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagramFiberRepresentatives/article.tex --lean tests/GapDiagramFiberRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagramFiberRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagramFiberRepresentatives "article.tex" "fnv1a64:9c82a861c5173d89" with GapDiagramFiberRepresentatives.vocabulary
