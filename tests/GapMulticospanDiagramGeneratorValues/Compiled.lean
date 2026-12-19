import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects and generating legs of a multicospan.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulticospanDiagramGeneratorValues/article.tex --lean tests/GapMulticospanDiagramGeneratorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulticospanDiagramGeneratorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulticospanDiagramGeneratorValues "article.tex" "fnv1a64:f0a47779c7bd4020" with GapMulticospanDiagramGeneratorValues.vocabulary
