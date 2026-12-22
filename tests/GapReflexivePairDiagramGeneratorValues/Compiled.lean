import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The shared section and induced endomorphisms in a reflexive pair diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflexivePairDiagramGeneratorValues/article.tex --lean tests/GapReflexivePairDiagramGeneratorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflexivePairDiagramGeneratorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflexivePairDiagramGeneratorValues "article.tex" "fnv1a64:221ab28d85b9c138" with GapReflexivePairDiagramGeneratorValues.vocabulary
