import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of the canonical Yoneda cocone on an element.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkYonedaElementCocones/article.tex --lean tests/GapShrunkYonedaElementCocones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkYonedaElementCocones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkYonedaElementCocones "article.tex" "fnv1a64:12c086241b78a04e" with GapShrunkYonedaElementCocones.vocabulary
