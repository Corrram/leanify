import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the transformation induced on monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonLiftedTransComponents/article.tex --lean tests/GapMonLiftedTransComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonLiftedTransComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonLiftedTransComponents "article.tex" "fnv1a64:37d17b9d75963006" with GapMonLiftedTransComponents.vocabulary
