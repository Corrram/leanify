import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity profunctor acts by composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdentityProfunctorEvaluation/article.tex --lean tests/GapIdentityProfunctorEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdentityProfunctorEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdentityProfunctorEvaluation "article.tex" "fnv1a64:9b839c180b5603df" with GapIdentityProfunctorEvaluation.vocabulary
