import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomials of degree at most three.
Regenerate the pin with

    lake exe leanify prepare tests/GapCubicTupleCorrespondence/article.tex --lean tests/GapCubicTupleCorrespondence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCubicTupleCorrespondence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCubicTupleCorrespondence "article.tex" "fnv1a64:5cfb68a175fc05b2" with GapCubicTupleCorrespondence.vocabulary
