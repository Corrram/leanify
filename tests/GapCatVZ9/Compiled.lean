import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, batch VZ, checkpoint 4) said through the categories and morphisms of batch U: values defined only under a condition on their argument (the chosen retraction of a split monomorphism and the chosen section of a split epimorphism in a category with zero morphisms, the classifying morphism of a monomorphism), and the morphisms into and out of the chosen cycles, opcycles and homology of the short complex of two composable morphisms (homology projection and inclusion, the induced morphisms of the cycles and opcycles, lifts to the cycles and descents from the opcycles, the comparison of left and right homology, image-kernel and cokernel-coimage morphisms), each defined where the short complex has the homology it names.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatVZ9/article.tex --lean tests/GapCatVZ9/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatVZ9.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatVZ9 "article.tex" "fnv1a64:a4c6133a259be470" with GapCatVZ9.vocabulary
