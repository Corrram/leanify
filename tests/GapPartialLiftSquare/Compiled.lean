import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutativity of the square at an intermediate stage of a transfinite lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialLiftSquare/article.tex --lean tests/GapPartialLiftSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialLiftSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialLiftSquare "article.tex" "fnv1a64:728daa2bd804c291" with GapPartialLiftSquare.vocabulary
