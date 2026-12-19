import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of the identity comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedPseudofunctorUnits/article.tex --lean tests/GapTransportedPseudofunctorUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedPseudofunctorUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedPseudofunctorUnits "article.tex" "fnv1a64:599440c58c85e927" with GapTransportedPseudofunctorUnits.vocabulary
