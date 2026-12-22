import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structure arrows of diagram lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceDiagramEvaluations/article.tex --lean tests/GapSliceDiagramEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceDiagramEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceDiagramEvaluations "article.tex" "fnv1a64:dc1489916049c804" with GapSliceDiagramEvaluations.vocabulary
