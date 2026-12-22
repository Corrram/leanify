import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Grade zero and homogeneous elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradeZeroStructures/article.tex --lean tests/GapGradeZeroStructures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradeZeroStructures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradeZeroStructures "article.tex" "fnv1a64:a7ae887853113f7d" with GapGradeZeroStructures.vocabulary
