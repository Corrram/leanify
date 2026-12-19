import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lie polynomial evaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieWordEvaluation/article.tex --lean tests/GapLieWordEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieWordEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieWordEvaluation "article.tex" "fnv1a64:d5f6df1a4e6066e6" with GapLieWordEvaluation.vocabulary
