import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutative Ore localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapOreLocalizationComparisons/article.tex --lean tests/GapOreLocalizationComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOreLocalizationComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOreLocalizationComparisons "article.tex" "fnv1a64:253374eddf3670b4" with GapOreLocalizationComparisons.vocabulary
