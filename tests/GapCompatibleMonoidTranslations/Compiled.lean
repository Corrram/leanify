import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions by translation.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompatibleMonoidTranslations/article.tex --lean tests/GapCompatibleMonoidTranslations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompatibleMonoidTranslations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompatibleMonoidTranslations "article.tex" "fnv1a64:b9965ce2f6050f61" with GapCompatibleMonoidTranslations.vocabulary
