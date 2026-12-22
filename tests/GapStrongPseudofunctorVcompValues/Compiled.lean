import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strong transformation vertical composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongPseudofunctorVcompValues/article.tex --lean tests/GapStrongPseudofunctorVcompValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongPseudofunctorVcompValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongPseudofunctorVcompValues "article.tex" "fnv1a64:6cdd937f191e4c5f" with GapStrongPseudofunctorVcompValues.vocabulary
