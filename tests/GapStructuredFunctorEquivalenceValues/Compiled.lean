import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The equivalence of structured arrow categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredFunctorEquivalenceValues/article.tex --lean tests/GapStructuredFunctorEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredFunctorEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredFunctorEquivalenceValues "article.tex" "fnv1a64:d0cd9cbcbb647b17" with GapStructuredFunctorEquivalenceValues.vocabulary
