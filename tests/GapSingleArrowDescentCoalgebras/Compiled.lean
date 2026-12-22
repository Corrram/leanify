import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The coalgebra of a singleton descent datum.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleArrowDescentCoalgebras/article.tex --lean tests/GapSingleArrowDescentCoalgebras/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleArrowDescentCoalgebras.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleArrowDescentCoalgebras "article.tex" "fnv1a64:25a43cb694efe676" with GapSingleArrowDescentCoalgebras.vocabulary
