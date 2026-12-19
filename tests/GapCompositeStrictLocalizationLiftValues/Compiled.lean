import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization under the composite strict localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompositeStrictLocalizationLiftValues/article.tex --lean tests/GapCompositeStrictLocalizationLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompositeStrictLocalizationLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompositeStrictLocalizationLiftValues "article.tex" "fnv1a64:b232826f6379cb79" with GapCompositeStrictLocalizationLiftValues.vocabulary
