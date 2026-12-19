import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit for functors into a product.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductFunctorCounitComponents/article.tex --lean tests/GapProductFunctorCounitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductFunctorCounitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductFunctorCounitComponents "article.tex" "fnv1a64:ef2591c3fd4cfe37" with GapProductFunctorCounitComponents.vocabulary
