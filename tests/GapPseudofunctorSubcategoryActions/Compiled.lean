import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Action on full subcategories.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudofunctorSubcategoryActions/article.tex --lean tests/GapPseudofunctorSubcategoryActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudofunctorSubcategoryActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudofunctorSubcategoryActions "article.tex" "fnv1a64:f691ac2067790915" with GapPseudofunctorSubcategoryActions.vocabulary
