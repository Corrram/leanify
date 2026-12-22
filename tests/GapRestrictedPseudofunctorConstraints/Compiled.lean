import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invertibility of the restricted pseudofunctor composition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedPseudofunctorConstraints/article.tex --lean tests/GapRestrictedPseudofunctorConstraints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedPseudofunctorConstraints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedPseudofunctorConstraints "article.tex" "fnv1a64:6da63273c9766b72" with GapRestrictedPseudofunctorConstraints.vocabulary
