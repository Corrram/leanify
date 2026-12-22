import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A criterion for left Kan base change.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftKanBaseChangeCriteria/article.tex --lean tests/GapLeftKanBaseChangeCriteria/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftKanBaseChangeCriteria.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftKanBaseChangeCriteria "article.tex" "fnv1a64:8f5c9c749ce96e16" with GapLeftKanBaseChangeCriteria.vocabulary
