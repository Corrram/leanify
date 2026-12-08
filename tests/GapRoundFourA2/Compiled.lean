import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The continuous functional calculus of the self-adjoint elements, central two-sided actions, multiply pretransitive and preprimitive actions, bounded bilinear maps, invariant sets of flows, and single rows of round four.
Regenerate the pin with

    lake exe leanify prepare tests/GapRoundFourA2/article.tex --lean tests/GapRoundFourA2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRoundFourA2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRoundFourA2 "article.tex" "fnv1a64:c32bf35ee0c6a396" with GapRoundFourA2.vocabulary
