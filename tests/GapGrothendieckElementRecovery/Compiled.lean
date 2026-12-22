import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Elements as objects of a Grothendieck construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckElementRecovery/article.tex --lean tests/GapGrothendieckElementRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckElementRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckElementRecovery "article.tex" "fnv1a64:b55173b30d230567" with GapGrothendieckElementRecovery.vocabulary
