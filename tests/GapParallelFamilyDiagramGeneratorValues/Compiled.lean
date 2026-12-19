import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of the generators of a parallel family diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapParallelFamilyDiagramGeneratorValues/article.tex --lean tests/GapParallelFamilyDiagramGeneratorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParallelFamilyDiagramGeneratorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParallelFamilyDiagramGeneratorValues "article.tex" "fnv1a64:71b8dac80b2c33c3" with GapParallelFamilyDiagramGeneratorValues.vocabulary
