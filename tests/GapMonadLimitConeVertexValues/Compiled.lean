import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The cone used to construct the algebra at a limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadLimitConeVertexValues/article.tex --lean tests/GapMonadLimitConeVertexValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadLimitConeVertexValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadLimitConeVertexValues "article.tex" "fnv1a64:0708d42fe173b354" with GapMonadLimitConeVertexValues.vocabulary
