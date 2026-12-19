import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the flipped currying comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapFlippedCurryingComponents/article.tex --lean tests/GapFlippedCurryingComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFlippedCurryingComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFlippedCurryingComponents "article.tex" "fnv1a64:fddd4abd0c5f2904" with GapFlippedCurryingComponents.vocabulary
