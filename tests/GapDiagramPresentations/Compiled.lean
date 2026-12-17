import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Joint cancellation.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagramPresentations/article.tex --lean tests/GapDiagramPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagramPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagramPresentations "article.tex" "fnv1a64:38bdf89968d063a7" with GapDiagramPresentations.vocabulary
