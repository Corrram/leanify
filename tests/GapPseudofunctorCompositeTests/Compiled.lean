import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An invertible comparison for a specified composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudofunctorCompositeTests/article.tex --lean tests/GapPseudofunctorCompositeTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudofunctorCompositeTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudofunctorCompositeTests "article.tex" "fnv1a64:8a69f82285731630" with GapPseudofunctorCompositeTests.vocabulary
