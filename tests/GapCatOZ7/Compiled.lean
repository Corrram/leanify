import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, agent OZ, checkpoint 3): morphisms defined only under a condition on an argument (the kernel and cokernel comparisons of a functor that preserves zero morphisms, the kernel and cokernel of a composite with a monomorphism, an epimorphism or an isomorphism), the isomorphisms of a functor that preserves biproducts or is eventually constant, and a limit as a subobject of a product and a colimit as a quotient of a coproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatOZ7/article.tex --lean tests/GapCatOZ7/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatOZ7.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatOZ7 "article.tex" "fnv1a64:251e7e9bc221bacf" with GapCatOZ7.vocabulary
