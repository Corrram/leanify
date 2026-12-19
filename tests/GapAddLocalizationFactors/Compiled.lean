import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Successive localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddLocalizationFactors/article.tex --lean tests/GapAddLocalizationFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddLocalizationFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddLocalizationFactors "article.tex" "fnv1a64:94f615a7fa166080" with GapAddLocalizationFactors.vocabulary
