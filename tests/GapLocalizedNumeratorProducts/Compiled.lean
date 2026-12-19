import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localizing a product of numerators.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedNumeratorProducts/article.tex --lean tests/GapLocalizedNumeratorProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedNumeratorProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedNumeratorProducts "article.tex" "fnv1a64:c675d5f33610c551" with GapLocalizedNumeratorProducts.vocabulary
