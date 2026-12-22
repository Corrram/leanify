import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects and generating legs of a multispan.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultispanDiagramGeneratorValues/article.tex --lean tests/GapMultispanDiagramGeneratorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultispanDiagramGeneratorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultispanDiagramGeneratorValues "article.tex" "fnv1a64:49de4e1e8a1c48d9" with GapMultispanDiagramGeneratorValues.vocabulary
