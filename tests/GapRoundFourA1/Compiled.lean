import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The continuous functional calculus of the self-adjoint elements, central two-sided actions, multiply pretransitive and preprimitive actions, bounded bilinear maps, invariant sets of flows, and single rows of round four.
Regenerate the pin with

    lake exe leanify prepare tests/GapRoundFourA1/article.tex --lean tests/GapRoundFourA1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRoundFourA1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRoundFourA1 "article.tex" "fnv1a64:c8759f08d6da7ce3" with GapRoundFourA1.vocabulary
