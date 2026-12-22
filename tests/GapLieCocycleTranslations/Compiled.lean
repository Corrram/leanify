import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalent Lie algebra extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieCocycleTranslations/article.tex --lean tests/GapLieCocycleTranslations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieCocycleTranslations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieCocycleTranslations "article.tex" "fnv1a64:f714034633da8e9c" with GapLieCocycleTranslations.vocabulary
