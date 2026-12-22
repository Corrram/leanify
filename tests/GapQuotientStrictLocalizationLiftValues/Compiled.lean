import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization under the quotient induced strict localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientStrictLocalizationLiftValues/article.tex --lean tests/GapQuotientStrictLocalizationLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientStrictLocalizationLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientStrictLocalizationLiftValues "article.tex" "fnv1a64:a1b3b1ceb9c7e805" with GapQuotientStrictLocalizationLiftValues.vocabulary
