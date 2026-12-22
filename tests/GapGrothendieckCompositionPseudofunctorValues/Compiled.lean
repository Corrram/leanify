import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the covariant Grothendieck composition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckCompositionPseudofunctorValues/article.tex --lean tests/GapGrothendieckCompositionPseudofunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckCompositionPseudofunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckCompositionPseudofunctorValues "article.tex" "fnv1a64:8a1ac2fdc062ca3e" with GapGrothendieckCompositionPseudofunctorValues.vocabulary
