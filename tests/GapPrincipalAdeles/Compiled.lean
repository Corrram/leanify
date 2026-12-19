import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonal adeles and the rational infinite place.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrincipalAdeles/article.tex --lean tests/GapPrincipalAdeles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrincipalAdeles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrincipalAdeles "article.tex" "fnv1a64:2765231ba08feda8" with GapPrincipalAdeles.vocabulary
