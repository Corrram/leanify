import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a precomposed shift transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecomposedDerivedShiftComponents/article.tex --lean tests/GapPrecomposedDerivedShiftComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecomposedDerivedShiftComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecomposedDerivedShiftComponents "article.tex" "fnv1a64:ba2948e2b0cfb320" with GapPrecomposedDerivedShiftComponents.vocabulary
