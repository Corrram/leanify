import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the isomorphism induced on additive monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddMonLiftedIsoComponents/article.tex --lean tests/GapAddMonLiftedIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddMonLiftedIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddMonLiftedIsoComponents "article.tex" "fnv1a64:edd437befd8524e3" with GapAddMonLiftedIsoComponents.vocabulary
