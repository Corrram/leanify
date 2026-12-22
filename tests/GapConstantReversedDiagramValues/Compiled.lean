import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the reversed constant diagram comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantReversedDiagramValues/article.tex --lean tests/GapConstantReversedDiagramValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantReversedDiagramValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantReversedDiagramValues "article.tex" "fnv1a64:97e1193e4a02fb2e" with GapConstantReversedDiagramValues.vocabulary
