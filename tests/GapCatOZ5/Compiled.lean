import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, agent OZ, checkpoint 2): the comparison morphisms of a functor for pullbacks, pushouts, equalizers, coequalizers, initial and terminal objects, products, coproducts, biproducts and limits and colimits of a diagram, the pushout-product and the pullback-hom of two morphisms, image maps of a commutative square, the limits of a shape of the objects of a class, and canonical isomorphisms of pullbacks with products and diagonals, the binary product comparisons, and the zero-pullback, image precomposition and image-kernel morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatOZ5/article.tex --lean tests/GapCatOZ5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatOZ5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatOZ5 "article.tex" "fnv1a64:05facb348ad81a67" with GapCatOZ5.vocabulary
