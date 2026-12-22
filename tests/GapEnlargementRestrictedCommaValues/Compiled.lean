import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under the property enlargement functor on restricted comma categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnlargementRestrictedCommaValues/article.tex --lean tests/GapEnlargementRestrictedCommaValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnlargementRestrictedCommaValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnlargementRestrictedCommaValues "article.tex" "fnv1a64:4772f2ab76a0449d" with GapEnlargementRestrictedCommaValues.vocabulary
