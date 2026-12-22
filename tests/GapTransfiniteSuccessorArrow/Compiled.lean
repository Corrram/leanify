import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first successor arrow in a transfinite construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteSuccessorArrow/article.tex --lean tests/GapTransfiniteSuccessorArrow/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteSuccessorArrow.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteSuccessorArrow "article.tex" "fnv1a64:48ff13bff3b85462" with GapTransfiniteSuccessorArrow.vocabulary
