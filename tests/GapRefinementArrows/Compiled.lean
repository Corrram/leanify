import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorizations and refinements.
Regenerate the pin with

    lake exe leanify prepare tests/GapRefinementArrows/article.tex --lean tests/GapRefinementArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRefinementArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRefinementArrows "article.tex" "fnv1a64:455e5f5006ee09ba" with GapRefinementArrows.vocabulary
