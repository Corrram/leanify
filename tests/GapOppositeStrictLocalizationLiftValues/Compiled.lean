import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization under the opposite strict localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeStrictLocalizationLiftValues/article.tex --lean tests/GapOppositeStrictLocalizationLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeStrictLocalizationLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeStrictLocalizationLiftValues "article.tex" "fnv1a64:bfe27c5b2223e74b" with GapOppositeStrictLocalizationLiftValues.vocabulary
