import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering both components of a transformation on a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapGluedJoinTransformationValues/article.tex --lean tests/GapGluedJoinTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGluedJoinTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGluedJoinTransformationValues "article.tex" "fnv1a64:32404bdb05337aaf" with GapGluedJoinTransformationValues.vocabulary
