import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cocones of types.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoconeTypeActions/article.tex --lean tests/GapCoconeTypeActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoconeTypeActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoconeTypeActions "article.tex" "fnv1a64:690f7e0942f1285a" with GapCoconeTypeActions.vocabulary
