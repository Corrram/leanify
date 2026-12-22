import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sheaf conditions after forgetting structure.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderlyingSheafConditions/article.tex --lean tests/GapUnderlyingSheafConditions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderlyingSheafConditions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderlyingSheafConditions "article.tex" "fnv1a64:86e5afe31f75b574" with GapUnderlyingSheafConditions.vocabulary
