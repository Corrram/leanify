import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The tensor product of a monoidal category of the article as notation (full Mathlib support, batch MO, checkpoint 1): `X\otimes Y` of two objects, `f\otimes g` of two morphisms, and the whiskerings `X\otimes g`, `f\otimes Y`, also at the ends of a morphism (`f\colon X\otimes Y\to Z`). Then the rows of the ledger that need it: internal homs and currying in a monoidal closed category, the middle four interchange of a braided category, the comparison morphisms of a functor between cartesian monoidal categories, and the tensor product as a functor on `C\times C` and into `\mathrm{Fun}(C,\mathrm{Fun}(C,C))`.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonMO1/article.tex --lean tests/GapMonMO1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonMO1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonMO1 "article.tex" "fnv1a64:7e95f8fa3c97ae61" with GapMonMO1.vocabulary
