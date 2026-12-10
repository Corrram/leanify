import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, agent OX, checkpoint 1): the arrow category Arr(C) and the subobjects Sub(X) of an object as types that the reading builds (stated as Mathlib Arrow C and Subobject X), the source and target functors, the pushout product, the underlying object and the inclusion of a subobject, the subobjects of a monomorphism, a kernel, an image and an equalizer, factorization through a subobject, intersections, pullbacks and images of subobjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatOX1/article.tex --lean tests/GapCatOX1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatOX1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatOX1 "article.tex" "fnv1a64:c7f4d21ebad3c015" with GapCatOX1.vocabulary
