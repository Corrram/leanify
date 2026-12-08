import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rectangular matrices as families of maps indexed by two types, matrices indexed by a finite totally ordered set in place of Fin n (Vandermonde, Sylvester), matrices over the integers and the rationals as real matrices, tuples as maps of a finite index set, digit sequences, complex polynomials.
Regenerate the pin with

    lake exe leanify prepare tests/GapTuplesMatrices3/article.tex --lean tests/GapTuplesMatrices3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTuplesMatrices3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapTuplesMatrices3 "article.tex" "fnv1a64:31b2f0faad9f57ca" with GapTuplesMatrices3.vocabulary
