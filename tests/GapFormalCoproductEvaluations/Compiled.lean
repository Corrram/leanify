import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation on formal coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductEvaluations/article.tex --lean tests/GapFormalCoproductEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductEvaluations "article.tex" "fnv1a64:2e330fa9cf671c7a" with GapFormalCoproductEvaluations.vocabulary
