import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse unit of the structured projection equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredProjectionEquivalenceUnitValues/article.tex --lean tests/GapStructuredProjectionEquivalenceUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredProjectionEquivalenceUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredProjectionEquivalenceUnitValues "article.tex" "fnv1a64:b3a4e35781da178f" with GapStructuredProjectionEquivalenceUnitValues.vocabulary
