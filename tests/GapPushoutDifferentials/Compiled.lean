import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentials under pushout.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutDifferentials/article.tex --lean tests/GapPushoutDifferentials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutDifferentials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutDifferentials "article.tex" "fnv1a64:487a7a10dba8d8a3" with GapPushoutDifferentials.vocabulary
