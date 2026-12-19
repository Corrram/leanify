import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutative squares of a morphism of short complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialSquares/article.tex --lean tests/GapDifferentialSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialSquares "article.tex" "fnv1a64:0e40723a946f0914" with GapDifferentialSquares.vocabulary
