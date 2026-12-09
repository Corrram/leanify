import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about cochain complexes of a category with zero morphisms (`Let $K$ be a cochain complex in $C$.`, `CochainComplex C ℤ`): the object and the differential in degree `n` (`K.X n`, `K.d n (n+1)`), exactness in a degree (`K.ExactAt n`) and acyclicity.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatU8/article.tex --lean tests/GapCatU8/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatU8.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatU8 "article.tex" "fnv1a64:8f4a8db550973934" with GapCatU8.vocabulary
