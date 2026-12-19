import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Agreement of the two orders of Yoneda evaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverDenseYonedaValues/article.tex --lean tests/GapCoverDenseYonedaValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverDenseYonedaValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverDenseYonedaValues "article.tex" "fnv1a64:73f15664330e6ba1" with GapCoverDenseYonedaValues.vocabulary
