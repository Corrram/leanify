import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Translations by units.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitTranslations/article.tex --lean tests/GapUnitTranslations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitTranslations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitTranslations "article.tex" "fnv1a64:b52b17ebd76a1c70" with GapUnitTranslations.vocabulary
