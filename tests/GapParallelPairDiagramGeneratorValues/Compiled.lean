import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of the generators of the parallel pair diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapParallelPairDiagramGeneratorValues/article.tex --lean tests/GapParallelPairDiagramGeneratorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParallelPairDiagramGeneratorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParallelPairDiagramGeneratorValues "article.tex" "fnv1a64:512e3251e406ed3c" with GapParallelPairDiagramGeneratorValues.vocabulary
