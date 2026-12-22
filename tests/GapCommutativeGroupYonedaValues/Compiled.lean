import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Precomposition in the Yoneda presheaf of an internal commutative group.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativeGroupYonedaValues/article.tex --lean tests/GapCommutativeGroupYonedaValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativeGroupYonedaValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativeGroupYonedaValues "article.tex" "fnv1a64:cf2015d9a3345751" with GapCommutativeGroupYonedaValues.vocabulary
