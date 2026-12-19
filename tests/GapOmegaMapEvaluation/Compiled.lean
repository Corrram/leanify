import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of continuous maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapOmegaMapEvaluation/article.tex --lean tests/GapOmegaMapEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOmegaMapEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOmegaMapEvaluation "article.tex" "fnv1a64:6c3608f382072880" with GapOmegaMapEvaluation.vocabulary
