import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, agent FM, checkpoint 1): families of morphisms of a category bound as Lean dependent functions (Let (f_i: X -> Y_i)_{i in I} be a family of morphisms), their products, coproducts and biproducts, wide pullbacks, pushouts, equalizers and coequalizers, effective epimorphic families.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatFM1/article.tex --lean tests/GapCatFM1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatFM1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatFM1 "article.tex" "fnv1a64:fa8b7f4cacc327ea" with GapCatFM1.vocabulary
