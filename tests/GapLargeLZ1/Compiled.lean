import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about schemes (Mathlib `AlgebraicGeometry.Scheme`, a large category: its objects in `Type 1`), read as objects of a sort of the vocabulary with the category class at its universe: properties of a scheme and of a morphism of schemes, composites of morphisms, and the spectrum of a commutative ring of the article.
Regenerate the pin with

    lake exe leanify prepare tests/GapLargeLZ1/article.tex --lean tests/GapLargeLZ1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLargeLZ1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLargeLZ1 "article.tex" "fnv1a64:9ae8f61210b733a4" with GapLargeLZ1.vocabulary
