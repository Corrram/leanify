import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations with an argument or a result of a bundled type said of the objects of the article: the absolute norm of an ideal, p-radical ring homomorphisms, Lagrange interpolation and the sum of the iterated derivatives of a polynomial, the normalized trace of an algebraic extension, additive and multiplicative characters with their Gauss and Jacobi sums, the derivative of a differential ring, uniformizers and valuations of rank at most one, Euclidean absolute values.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceX6/article.tex --lean tests/GapDeviceX6/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceX6.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceX6 "article.tex" "fnv1a64:df7c1dd473377bf2" with GapDeviceX6.vocabulary
