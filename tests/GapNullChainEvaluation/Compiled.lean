import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a chain of length zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapNullChainEvaluation/article.tex --lean tests/GapNullChainEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNullChainEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNullChainEvaluation "article.tex" "fnv1a64:71417b52addffc9b" with GapNullChainEvaluation.vocabulary
