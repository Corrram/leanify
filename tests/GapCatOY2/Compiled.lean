import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, agent OY, checkpoint 1): the slice category $C/X$ and the coslice category $X/C$ as categories that the reading builds (stated as Mathlib Over X and Under X), the forgetful, postcomposition, precomposition, pullback and pushout functors, the functor of a functor between slice categories, products and coproducts with the base, their isomorphisms, adjunctions and equivalences, classes of morphisms of a slice category, and pseudo-equality in an abelian category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatOY2/article.tex --lean tests/GapCatOY2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatOY2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatOY2 "article.tex" "fnv1a64:3a1368a001d27e72" with GapCatOY2.vocabulary
