import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a map from a free module sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeSheafEvaluations/article.tex --lean tests/GapFreeSheafEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeSheafEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeSheafEvaluations "article.tex" "fnv1a64:b8bd0cb755c241f3" with GapFreeSheafEvaluations.vocabulary
