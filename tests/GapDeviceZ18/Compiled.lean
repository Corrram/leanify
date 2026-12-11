import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (wave 2 of full Mathlib support, 2026-12-09, after checkpoint 4) said through the categories and functors of batch U: properties of a functor (creating finite coproducts, reflecting finite products and coproducts, reflecting effective epimorphisms, finite effective epimorphic families, projective and injective objects), isomorphisms of categories and exponential ideals, preserving biproducts, pointwise Kan extensions at an object, and the tensor functors of a monoidal category.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceZ18/article.tex --lean tests/GapDeviceZ18/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceZ18.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceZ18 "article.tex" "fnv1a64:83151ad244fd9b7c" with GapDeviceZ18.vocabulary
