import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Translations on function spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteRegularTranslations/article.tex --lean tests/GapFiniteRegularTranslations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteRegularTranslations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteRegularTranslations "article.tex" "fnv1a64:04e38b45a996eb4b" with GapFiniteRegularTranslations.vocabulary
