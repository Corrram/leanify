import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invariant submodules under evaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialEvaluationInvariantSubmodules/article.tex --lean tests/GapPolynomialEvaluationInvariantSubmodules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialEvaluationInvariantSubmodules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialEvaluationInvariantSubmodules "article.tex" "fnv1a64:9b502f20b1de733a" with GapPolynomialEvaluationInvariantSubmodules.vocabulary
