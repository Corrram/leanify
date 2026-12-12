import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about a functor of two variables applied to two complexes (`Let $F\colon C\to\mathrm{Fun}(C,D)$ be a functor.`): the condition that the total complex exists, the total complex, the inclusion of a summand and the morphism that two chain maps induce, and the same for the tensor product of two complexes of a monoidal preadditive category.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomHD1/article.tex --lean tests/GapHomHD1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomHD1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomHD1 "article.tex" "fnv1a64:f239c1202f2ae77d" with GapHomHD1.vocabulary
