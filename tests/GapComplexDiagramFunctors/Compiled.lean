import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functors on complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexDiagramFunctors/article.tex --lean tests/GapComplexDiagramFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexDiagramFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexDiagramFunctors "article.tex" "fnv1a64:544b2118e2521698" with GapComplexDiagramFunctors.vocabulary
