import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Support of a bounded union after adjoining an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalDiagramUnions/article.tex --lean tests/GapTerminalDiagramUnions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalDiagramUnions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalDiagramUnions "article.tex" "fnv1a64:c0c451c8b98c1a20" with GapTerminalDiagramUnions.vocabulary
