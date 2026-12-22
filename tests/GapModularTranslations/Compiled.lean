import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Translation of forms on the upper half plane.
Regenerate the pin with

    lake exe leanify prepare tests/GapModularTranslations/article.tex --lean tests/GapModularTranslations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModularTranslations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModularTranslations "article.tex" "fnv1a64:32d85ea19cb4c64e" with GapModularTranslations.vocabulary
