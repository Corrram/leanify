import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying inclusion of a complement for a finite group action.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteActionComplementInclusions/article.tex --lean tests/GapFiniteActionComplementInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteActionComplementInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteActionComplementInclusions "article.tex" "fnv1a64:bac72d92949c78c5" with GapFiniteActionComplementInclusions.vocabulary
