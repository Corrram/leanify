import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrow map of a strictly unitary pseudofunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictlyUnitaryPseudofunctorArrowValues/article.tex --lean tests/GapStrictlyUnitaryPseudofunctorArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictlyUnitaryPseudofunctorArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictlyUnitaryPseudofunctorArrowValues "article.tex" "fnv1a64:df80fde34d164402" with GapStrictlyUnitaryPseudofunctorArrowValues.vocabulary
