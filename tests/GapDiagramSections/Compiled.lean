import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonals and restrictions.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagramSections/article.tex --lean tests/GapDiagramSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagramSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagramSections "article.tex" "fnv1a64:8982f033ef452666" with GapDiagramSections.vocabulary
