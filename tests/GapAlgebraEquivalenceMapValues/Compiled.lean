import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying algebra arrow across an endofunctor equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraEquivalenceMapValues/article.tex --lean tests/GapAlgebraEquivalenceMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraEquivalenceMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraEquivalenceMapValues "article.tex" "fnv1a64:f7c9f0f33a8ba52e" with GapAlgebraEquivalenceMapValues.vocabulary
