import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization under the product category strict localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductStrictLocalizationLiftValues/article.tex --lean tests/GapProductStrictLocalizationLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductStrictLocalizationLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductStrictLocalizationLiftValues "article.tex" "fnv1a64:2f36a99d05e23e41" with GapProductStrictLocalizationLiftValues.vocabulary
