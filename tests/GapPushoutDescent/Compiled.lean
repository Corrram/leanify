import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restrictions of the induced pushout map.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutDescent/article.tex --lean tests/GapPushoutDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutDescent "article.tex" "fnv1a64:f8850833372752f4" with GapPushoutDescent.vocabulary
