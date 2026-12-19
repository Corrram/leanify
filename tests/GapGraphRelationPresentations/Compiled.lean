import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations and graphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphRelationPresentations/article.tex --lean tests/GapGraphRelationPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphRelationPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphRelationPresentations "article.tex" "fnv1a64:a7117809ed45d838" with GapGraphRelationPresentations.vocabulary
