import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the contravariant Grothendieck identity comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoGrothendieckIdentityPseudofunctorValues/article.tex --lean tests/GapCoGrothendieckIdentityPseudofunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoGrothendieckIdentityPseudofunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoGrothendieckIdentityPseudofunctorValues "article.tex" "fnv1a64:3235bb4f391af14f" with GapCoGrothendieckIdentityPseudofunctorValues.vocabulary
