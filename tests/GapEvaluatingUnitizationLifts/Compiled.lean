import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of extended algebra homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapEvaluatingUnitizationLifts/article.tex --lean tests/GapEvaluatingUnitizationLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEvaluatingUnitizationLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEvaluatingUnitizationLifts "article.tex" "fnv1a64:db680b159889e4ea" with GapEvaluatingUnitizationLifts.vocabulary
