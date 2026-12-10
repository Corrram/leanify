import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The tensor product of two algebras over a commutative ring as an algebra, and the base change of a module along an algebra as a module over the algebra (batch MN, 2026-12-10): products of pure tensors, the unit, commutativity, scalars of the algebra on the tensor product, and the base change of a submodule.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorMN2/article.tex --lean tests/GapTensorMN2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorMN2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorMN2 "article.tex" "fnv1a64:11edce45402dce87" with GapTensorMN2.vocabulary
