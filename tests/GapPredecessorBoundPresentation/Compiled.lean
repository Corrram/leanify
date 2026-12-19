import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A predecessor lies above every strictly smaller element.
Regenerate the pin with

    lake exe leanify prepare tests/GapPredecessorBoundPresentation/article.tex --lean tests/GapPredecessorBoundPresentation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPredecessorBoundPresentation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPredecessorBoundPresentation "article.tex" "fnv1a64:eae0f311fb2cffe9" with GapPredecessorBoundPresentation.vocabulary
