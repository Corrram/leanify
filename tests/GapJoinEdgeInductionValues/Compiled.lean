import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a definition by cases on join arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinEdgeInductionValues/article.tex --lean tests/GapJoinEdgeInductionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinEdgeInductionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinEdgeInductionValues "article.tex" "fnv1a64:3dd93680ef691d2b" with GapJoinEdgeInductionValues.vocabulary
