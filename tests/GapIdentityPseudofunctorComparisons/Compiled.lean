import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition constraints for the identity pseudofunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdentityPseudofunctorComparisons/article.tex --lean tests/GapIdentityPseudofunctorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdentityPseudofunctorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdentityPseudofunctorComparisons "article.tex" "fnv1a64:4ce8f6d4e9283293" with GapIdentityPseudofunctorComparisons.vocabulary
