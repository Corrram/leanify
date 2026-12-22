import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison after undoing and reapplying opposites.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeFunctorReturnComponents/article.tex --lean tests/GapOppositeFunctorReturnComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeFunctorReturnComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeFunctorReturnComponents "article.tex" "fnv1a64:f75d856cedac9122" with GapOppositeFunctorReturnComponents.vocabulary
