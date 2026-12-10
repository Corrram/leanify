import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about large concrete categories (Mathlib `CommRingCat`, `RingCat`, `TopCat`, `GrpCat`, `AddCommGrpCat`, `SSet`, each in `Type 1`), read as objects of sorts of the vocabulary with the category class at their universe; the spectrum of an object of the category of commutative rings, the ring of global sections of a scheme and the morphisms that they induce; morphisms of schemes over geometric points.
Regenerate the pin with

    lake exe leanify prepare tests/GapLargeLZ3/article.tex --lean tests/GapLargeLZ3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLargeLZ3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLargeLZ3 "article.tex" "fnv1a64:d35c15774f822c39" with GapLargeLZ3.vocabulary
