import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating nonempty words.
Regenerate the pin with

    lake exe leanify prepare tests/GapWordEvaluations/article.tex --lean tests/GapWordEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWordEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWordEvaluations "article.tex" "fnv1a64:3c72dd5c71032810" with GapWordEvaluations.vocabulary
