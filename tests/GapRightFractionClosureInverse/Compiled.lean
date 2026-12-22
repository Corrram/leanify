import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion of a composite of two generators in the right multiplicative closure.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightFractionClosureInverse/article.tex --lean tests/GapRightFractionClosureInverse/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightFractionClosureInverse.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightFractionClosureInverse "article.tex" "fnv1a64:76184cd7c65c70b2" with GapRightFractionClosureInverse.vocabulary
