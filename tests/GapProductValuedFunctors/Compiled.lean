import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functors to a product of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductValuedFunctors/article.tex --lean tests/GapProductValuedFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductValuedFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductValuedFunctors "article.tex" "fnv1a64:1f8c4f9fd7ee29f7" with GapProductValuedFunctors.vocabulary
