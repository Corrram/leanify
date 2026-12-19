import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing the cone and cocone at a terminal index.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalDiagramLegInverses/article.tex --lean tests/GapTerminalDiagramLegInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalDiagramLegInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalDiagramLegInverses "article.tex" "fnv1a64:16233e0214a3d711" with GapTerminalDiagramLegInverses.vocabulary
