import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection through the Yoneda equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaElementProjections/article.tex --lean tests/GapYonedaElementProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaElementProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaElementProjections "article.tex" "fnv1a64:fe7cc9c8fd4a1f91" with GapYonedaElementProjections.vocabulary
