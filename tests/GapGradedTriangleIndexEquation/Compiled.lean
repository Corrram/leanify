import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Both associations of a triple degree agree in the graded triangle identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTriangleIndexEquation/article.tex --lean tests/GapGradedTriangleIndexEquation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTriangleIndexEquation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTriangleIndexEquation "article.tex" "fnv1a64:eae9679e447f8b3b" with GapGradedTriangleIndexEquation.vocabulary
