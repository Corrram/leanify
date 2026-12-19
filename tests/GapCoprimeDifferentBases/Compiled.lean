import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral bases for coprime differents.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoprimeDifferentBases/article.tex --lean tests/GapCoprimeDifferentBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoprimeDifferentBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoprimeDifferentBases "article.tex" "fnv1a64:458abf6dea752ea9" with GapCoprimeDifferentBases.vocabulary
