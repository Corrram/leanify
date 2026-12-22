import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Realizing the inverse limit of finite Galois groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteGaloisRestrictions/article.tex --lean tests/GapFiniteGaloisRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteGaloisRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteGaloisRestrictions "article.tex" "fnv1a64:58300279536d6619" with GapFiniteGaloisRestrictions.vocabulary
