import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of the inverse functor comparison with passage to the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapInverseEquivalenceFunctorValues/article.tex --lean tests/GapInverseEquivalenceFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInverseEquivalenceFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInverseEquivalenceFunctorValues "article.tex" "fnv1a64:0e3ba42ff5c5628a" with GapInverseEquivalenceFunctorValues.vocabulary
