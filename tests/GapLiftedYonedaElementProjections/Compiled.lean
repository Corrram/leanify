import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection through the lifted Yoneda equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedYonedaElementProjections/article.tex --lean tests/GapLiftedYonedaElementProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedYonedaElementProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedYonedaElementProjections "article.tex" "fnv1a64:e544dad58d9940eb" with GapLiftedYonedaElementProjections.vocabulary
