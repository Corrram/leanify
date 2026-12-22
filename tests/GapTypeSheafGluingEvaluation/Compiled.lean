import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a glued section on the site of types.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeSheafGluingEvaluation/article.tex --lean tests/GapTypeSheafGluingEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeSheafGluingEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeSheafGluingEvaluation "article.tex" "fnv1a64:f4e0d0c2bed12983" with GapTypeSheafGluingEvaluation.vocabulary
