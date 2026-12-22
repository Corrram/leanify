import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The equivalence on opposite hom sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeHomEquivalenceValues/article.tex --lean tests/GapOppositeHomEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeHomEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeHomEquivalenceValues "article.tex" "fnv1a64:776edd264be7d77d" with GapOppositeHomEquivalenceValues.vocabulary
