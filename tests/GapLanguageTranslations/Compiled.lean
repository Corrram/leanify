import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Translating terms and formulas.
Regenerate the pin with

    lake exe leanify prepare tests/GapLanguageTranslations/article.tex --lean tests/GapLanguageTranslations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLanguageTranslations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLanguageTranslations "article.tex" "fnv1a64:8056ede9ffe539e7" with GapLanguageTranslations.vocabulary
