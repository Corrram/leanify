import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrow map of a strict pseudofunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictPseudofunctorArrowValues/article.tex --lean tests/GapStrictPseudofunctorArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictPseudofunctorArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictPseudofunctorArrowValues "article.tex" "fnv1a64:a4291fa4a60f9c93" with GapStrictPseudofunctorArrowValues.vocabulary
