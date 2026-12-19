import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the associator for localized bifunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedAssociativityTransformations/article.tex --lean tests/GapLocalizedAssociativityTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedAssociativityTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedAssociativityTransformations "article.tex" "fnv1a64:61656adebca42ae3" with GapLocalizedAssociativityTransformations.vocabulary
