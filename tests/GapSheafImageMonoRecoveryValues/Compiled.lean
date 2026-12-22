import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The mono factorization underlying the sheaf image.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafImageMonoRecoveryValues/article.tex --lean tests/GapSheafImageMonoRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafImageMonoRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafImageMonoRecoveryValues "article.tex" "fnv1a64:0451bd603120e733" with GapSheafImageMonoRecoveryValues.vocabulary
