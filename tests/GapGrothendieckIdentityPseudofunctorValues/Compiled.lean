import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the covariant Grothendieck identity comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckIdentityPseudofunctorValues/article.tex --lean tests/GapGrothendieckIdentityPseudofunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckIdentityPseudofunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckIdentityPseudofunctorValues "article.tex" "fnv1a64:93e5018e1e3e040e" with GapGrothendieckIdentityPseudofunctorValues.vocabulary
