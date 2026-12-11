import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, batch VZ, checkpoint 1) said through the categories, functors and classes of batch U: short complexes said by their two morphisms (homology, cycles, opcycles up to isomorphism), classes of morphisms and of objects of model categories, Serre classes and closure properties of classes of objects, relations of classes of morphisms (factorization systems, descent, cancellation), local objects and morphisms, shifts, and morphisms of abelian categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatVZ3/article.tex --lean tests/GapCatVZ3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatVZ3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatVZ3 "article.tex" "fnv1a64:6de39e76bec03ab3" with GapCatVZ3.vocabulary
