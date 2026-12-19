import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the contravariant Grothendieck composition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoGrothendieckCompositionPseudofunctorValues/article.tex --lean tests/GapCoGrothendieckCompositionPseudofunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoGrothendieckCompositionPseudofunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoGrothendieckCompositionPseudofunctorValues "article.tex" "fnv1a64:3c7076f22f175643" with GapCoGrothendieckCompositionPseudofunctorValues.vocabulary
