import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action of the induced pseudofunctor on two cells.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocallyDiscretePseudofunctorArrows/article.tex --lean tests/GapLocallyDiscretePseudofunctorArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocallyDiscretePseudofunctorArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocallyDiscretePseudofunctorArrows "article.tex" "fnv1a64:393639197b927266" with GapLocallyDiscretePseudofunctorArrows.vocabulary
