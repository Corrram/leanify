import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products of two modules over a commutative ring (batch MN, 2026-12-09): $M\otimes_R N$ as a type of the article, the pure tensors $m\otimes n$, the tensor product of two linear maps, tensoring a linear map on one side, the swap of the factors, the ring as a factor, the comultiplication of a coalgebra, the multiplication of an algebra and the inclusions of two algebras into their tensor product.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorMN1/article.tex --lean tests/GapTensorMN1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorMN1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorMN1 "article.tex" "fnv1a64:3fc8766b7471111a" with GapTensorMN1.vocabulary
