import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The opposite functor equivalence on objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeFunctorEquivalenceValues/article.tex --lean tests/GapOppositeFunctorEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeFunctorEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeFunctorEquivalenceValues "article.tex" "fnv1a64:2c988fb6e69704c0" with GapOppositeFunctorEquivalenceValues.vocabulary
