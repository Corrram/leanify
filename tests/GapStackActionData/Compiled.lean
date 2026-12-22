import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Stack updates.
Regenerate the pin with

    lake exe leanify prepare tests/GapStackActionData/article.tex --lean tests/GapStackActionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStackActionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStackActionData "article.tex" "fnv1a64:539c7a083ae9cdfb" with GapStackActionData.vocabulary
