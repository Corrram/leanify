import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse unit of the discrete structured arrow equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredDiscreteUnitValues/article.tex --lean tests/GapStructuredDiscreteUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredDiscreteUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredDiscreteUnitValues "article.tex" "fnv1a64:53f69a640c4bf2e0" with GapStructuredDiscreteUnitValues.vocabulary
