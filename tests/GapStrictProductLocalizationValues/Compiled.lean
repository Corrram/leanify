import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through a product of localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictProductLocalizationValues/article.tex --lean tests/GapStrictProductLocalizationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictProductLocalizationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictProductLocalizationValues "article.tex" "fnv1a64:7100bdba45e224ae" with GapStrictProductLocalizationValues.vocabulary
