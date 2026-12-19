import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying map of a Yoneda arrow of elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaElementArrows/article.tex --lean tests/GapYonedaElementArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaElementArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaElementArrows "article.tex" "fnv1a64:d286945ebb46d1fa" with GapYonedaElementArrows.vocabulary
