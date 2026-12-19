import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting structure on a bialgebra equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapBialgebraForgetfulMaps/article.tex --lean tests/GapBialgebraForgetfulMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBialgebraForgetfulMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBialgebraForgetfulMaps "article.tex" "fnv1a64:6d2727b6cf4728eb" with GapBialgebraForgetfulMaps.vocabulary
