import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (wave 2 of full Mathlib support, 2026-12-09) said through the categories and functors of batch U: properties of a functor between two categories (monoidal, braided, reflective, monadic, creating limits, dense, flat, preserving homology, ...), relations of a functor with a diagram, a category of indices or a functor of a third category (preserving or creating the limit of a diagram, limits of a shape, Kan extensions), with a type of the article (commuting with shifts, linear over a ring), and the shift functors of a shifted category.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceZ15/article.tex --lean tests/GapDeviceZ15/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceZ15.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceZ15 "article.tex" "fnv1a64:0c045a875a749ffe" with GapDeviceZ15.vocabulary
