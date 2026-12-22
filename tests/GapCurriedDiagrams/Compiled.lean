import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Permuting variables and currying.
Regenerate the pin with

    lake exe leanify prepare tests/GapCurriedDiagrams/article.tex --lean tests/GapCurriedDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCurriedDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCurriedDiagrams "article.tex" "fnv1a64:485027c86689a3cc" with GapCurriedDiagrams.vocabulary
