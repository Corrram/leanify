import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the flipped uncurrying comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapFlippedUncurryingComponents/article.tex --lean tests/GapFlippedUncurryingComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFlippedUncurryingComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFlippedUncurryingComponents "article.tex" "fnv1a64:71661851f42b832f" with GapFlippedUncurryingComponents.vocabulary
