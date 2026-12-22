import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit of the functor category equivalence for actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionEquivalenceCounitValues/article.tex --lean tests/GapActionEquivalenceCounitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionEquivalenceCounitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionEquivalenceCounitValues "article.tex" "fnv1a64:02127c2b44769e76" with GapActionEquivalenceCounitValues.vocabulary
