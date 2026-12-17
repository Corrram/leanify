import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Grothendieck construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieck/article.tex --lean tests/GapGrothendieck/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieck.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieck "article.tex" "fnv1a64:d0feeb8189ac0b46" with GapGrothendieck.vocabulary
