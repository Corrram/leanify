import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying monoid map of a commutative monoid morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativeMonoidArrowAssembly/article.tex --lean tests/GapCommutativeMonoidArrowAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativeMonoidArrowAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativeMonoidArrowAssembly "article.tex" "fnv1a64:30e24e06e83d61cc" with GapCommutativeMonoidArrowAssembly.vocabulary
