import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a one arrow diagram from its corresponding arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapArrowDiagramRecovery/article.tex --lean tests/GapArrowDiagramRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArrowDiagramRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArrowDiagramRecovery "article.tex" "fnv1a64:60b851804af9e6ab" with GapArrowDiagramRecovery.vocabulary
