import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, batch VZ, checkpoint 1) said through the categories, functors and classes of batch U: short complexes said by their two morphisms (homology, cycles, opcycles up to isomorphism), classes of morphisms and of objects of model categories, Serre classes and closure properties of classes of objects, relations of classes of morphisms (factorization systems, descent, cancellation), local objects and morphisms, shifts, and morphisms of abelian categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatVZ1/article.tex --lean tests/GapCatVZ1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatVZ1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatVZ1 "article.tex" "fnv1a64:e6163edf95188949" with GapCatVZ1.vocabulary
