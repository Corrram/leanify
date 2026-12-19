import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjoining an object to a single diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjoinedTerminalDiagramSupport/article.tex --lean tests/GapAdjoinedTerminalDiagramSupport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjoinedTerminalDiagramSupport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjoinedTerminalDiagramSupport "article.tex" "fnv1a64:6c4c33d1e7c67461" with GapAdjoinedTerminalDiagramSupport.vocabulary
