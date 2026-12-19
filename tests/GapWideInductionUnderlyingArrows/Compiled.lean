import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the condition on arrows of an induced wide category.
Regenerate the pin with

    lake exe leanify prepare tests/GapWideInductionUnderlyingArrows/article.tex --lean tests/GapWideInductionUnderlyingArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWideInductionUnderlyingArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWideInductionUnderlyingArrows "article.tex" "fnv1a64:f60c1fc13295e235" with GapWideInductionUnderlyingArrows.vocabulary
