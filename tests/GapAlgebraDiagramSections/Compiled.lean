import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections of algebra diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraDiagramSections/article.tex --lean tests/GapAlgebraDiagramSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraDiagramSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraDiagramSections "article.tex" "fnv1a64:4279e4a0dd1bfedd" with GapAlgebraDiagramSections.vocabulary
