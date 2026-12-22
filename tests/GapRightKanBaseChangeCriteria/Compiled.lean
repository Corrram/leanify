import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A criterion for right Kan base change.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanBaseChangeCriteria/article.tex --lean tests/GapRightKanBaseChangeCriteria/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanBaseChangeCriteria.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanBaseChangeCriteria "article.tex" "fnv1a64:66f54fc5b57e0d1d" with GapRightKanBaseChangeCriteria.vocabulary
