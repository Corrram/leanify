import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Operations on maps intertwining translations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTranslationIntertwining/article.tex --lean tests/GapTranslationIntertwining/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTranslationIntertwining.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTranslationIntertwining "article.tex" "fnv1a64:d552af70c266f059" with GapTranslationIntertwining.vocabulary
