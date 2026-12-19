import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of the equivalence for a comma map.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaMapEquivalenceUnitComponents/article.tex --lean tests/GapCommaMapEquivalenceUnitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaMapEquivalenceUnitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaMapEquivalenceUnitComponents "article.tex" "fnv1a64:b86ede18bb54c0fc" with GapCommaMapEquivalenceUnitComponents.vocabulary
