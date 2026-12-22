import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of the terminal vertex in a cardinal bounded diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallDiagramUniqueVertex/article.tex --lean tests/GapSmallDiagramUniqueVertex/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallDiagramUniqueVertex.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallDiagramUniqueVertex "article.tex" "fnv1a64:ddb9d43cf61ae7bf" with GapSmallDiagramUniqueVertex.vocabulary
