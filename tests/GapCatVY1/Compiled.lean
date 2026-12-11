import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functors about the product of two categories and the category of functors (full Mathlib support, batch VY, checkpoint 1): the left and the right section functors at an object, the swap functor of a product, the uncurried evaluation functor, the product of two natural transformations (`lpha	imeseta`), the classes of functors that preserve a limit or the limits of a shape, and functors of two variables that invert two classes of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatVY1/article.tex --lean tests/GapCatVY1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatVY1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatVY1 "article.tex" "fnv1a64:81852985091ec5a3" with GapCatVY1.vocabulary
