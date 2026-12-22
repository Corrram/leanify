import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relabeling bound indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelabeledVariableIndices/article.tex --lean tests/GapRelabeledVariableIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelabeledVariableIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelabeledVariableIndices "article.tex" "fnv1a64:a194c8693f433ef6" with GapRelabeledVariableIndices.vocabulary
