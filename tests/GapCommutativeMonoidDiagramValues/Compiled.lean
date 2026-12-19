import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutative monoids in a functor category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativeMonoidDiagramValues/article.tex --lean tests/GapCommutativeMonoidDiagramValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativeMonoidDiagramValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativeMonoidDiagramValues "article.tex" "fnv1a64:2da3478628fb15c0" with GapCommutativeMonoidDiagramValues.vocabulary
