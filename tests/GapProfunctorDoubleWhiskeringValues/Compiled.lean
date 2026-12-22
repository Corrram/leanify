import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise evaluation of a twice whiskered profunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapProfunctorDoubleWhiskeringValues/article.tex --lean tests/GapProfunctorDoubleWhiskeringValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProfunctorDoubleWhiskeringValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProfunctorDoubleWhiskeringValues "article.tex" "fnv1a64:ac9d6784f39eb0ea" with GapProfunctorDoubleWhiskeringValues.vocabulary
