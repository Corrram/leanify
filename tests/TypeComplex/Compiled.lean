import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the spaces over the complex numbers (the field `types` with the field `complex`): `a complex vector space`, `a complex normed space`, `a complex Banach space`, `a complex inner product space`, `a complex Hilbert space`; scalar multiples by complex numbers, the norm, the inner product with complex values and its conjugate, linear maps and subspaces. After a change of the article, update the pin:

    lake exe leanify prepare tests/TypeComplex/article.tex --lean tests/TypeComplex/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `types` and `complex`. -/
def TypeComplex.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article TypeComplex "article.tex" "fnv1a64:710833c3c6456f5d" with TypeComplex.vocabulary
