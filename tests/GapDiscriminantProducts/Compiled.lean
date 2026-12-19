import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The modular discriminant and its products.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscriminantProducts/article.tex --lean tests/GapDiscriminantProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscriminantProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscriminantProducts "article.tex" "fnv1a64:c230e9f43e1e4e5b" with GapDiscriminantProducts.vocabulary
