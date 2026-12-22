import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects and arrows of a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalLocalization/article.tex --lean tests/GapCategoricalLocalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalLocalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalLocalization "article.tex" "fnv1a64:932fb74d54096b18" with GapCategoricalLocalization.vocabulary
