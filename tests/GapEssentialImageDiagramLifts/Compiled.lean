import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the essential image lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapEssentialImageDiagramLifts/article.tex --lean tests/GapEssentialImageDiagramLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEssentialImageDiagramLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEssentialImageDiagramLifts "article.tex" "fnv1a64:ce36192d5f04e51f" with GapEssentialImageDiagramLifts.vocabulary
