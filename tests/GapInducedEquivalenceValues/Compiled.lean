import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced category equivalence recovers objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedEquivalenceValues/article.tex --lean tests/GapInducedEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedEquivalenceValues "article.tex" "fnv1a64:87ee8e72bb242919" with GapInducedEquivalenceValues.vocabulary
