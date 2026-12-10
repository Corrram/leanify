import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, agent OZ, checkpoint 4): morphisms that Mathlib builds from other morphisms and a proof of a condition on them (the factorization through an equalizer, a coequalizer, a pullback or pushout square, a kernel pair or a weak limit; the morphisms of kernels, cokernels, images, pullbacks and pushouts induced by a commuting diagram; the image comparisons under an isomorphism or a strong epi-mono factorisation; the weak limit of a functor that has one), and the product, coproduct and biproduct morphism of two isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatOZ8/article.tex --lean tests/GapCatOZ8/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatOZ8.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatOZ8 "article.tex" "fnv1a64:144aa72db55dbda3" with GapCatOZ8.vocabulary
